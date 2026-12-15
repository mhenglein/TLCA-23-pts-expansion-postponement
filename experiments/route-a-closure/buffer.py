"""Try to mix stages of a nonterminating call. See notes/route-a-buffer.md."""
from collections import Counter
from functools import lru_cache
from itertools import product
import json

from active import probe
from audit import ref
from beta import lift, steps
from bound import C, ID, ID_TYPE, depth
from data import WithJoins
from dependency import CAST, D, I, J, Y, programs
from hunt import tables
from loops import S as E, app, arr, lam, loop, pi, x, y, z, w
from feedback import nf, run
from overlap import normal
from predicate_loss import selectors, under


def machine(domains, outputs):
    """The outputs see g, x1, ..., xm (last variable has index 0)."""
    assert len(domains) == len(outputs) > 0
    result = E
    op = app(('v', len(outputs)), *outputs)
    for a in reversed(domains):
        result = arr(a, result)
        op = lam(a, op)
    return result, op


@lru_cache(128)
def stage(spec, i):
    result, op = spec
    wrapped = loop(op, i, result=result)

    def inline(h, k):
        if k:
            return lam(h[1], app(inline(h[2][1], k-1), h[2][2]))
        a, b = h[2], h[2][2]
        return lam(h[1], lam(a[1], lam(b[1], run(b[2], 1))))

    return app(wrapped[1][1], inline(wrapped[1][2], i), wrapped[2])


def split(t, n):
    tail = []
    for _ in range(n):
        assert t[0] == '@'
        tail.append(t[2])
        t = t[1]
    return t, tuple(reversed(tail))


def frames(spec, i, args):
    """Calculate the open bodies separately, using both substitutions."""
    m = len(args)
    call = stage(spec, i)
    fn = under(spec[1], stage(spec, i+1))
    t = app(call, *args)
    for _ in range(5 + 2*i):
        assert depth(t) > m
        yield t
        t = run(t, 1)
    for j, a in enumerate(args):
        assert t == app(fn, *args[j:]) and depth(t) == m-j
        yield t
        fn = under(fn[2], a)
        t = run(t, 1)
    assert t == fn and split(t, m)[0] == stage(spec, i+1)
    yield t


def read_transition(spec, i):
    """Read the transition without reducing its open outputs."""
    pre = run(stage(spec, i)[1], 4 + 2*i)
    assert pre[0] == 'lam'
    # Replace the last c by a function returning a fresh g (index zero).
    body = under(lift(pre[2], 1, 1), lam(E, lam(E, lam(E, w))))

    def project(t, d):
        if len(t) == 2:
            return t
        if depth(t) == 3:
            hd, _ = split(t, 3)
            g = ('v', d)
            if hd == lam(E, lam(E, lam(E, lift(g, 3)))):
                assert run(t, 3) == g
                return g
        return t[0], project(t[1], d), project(t[2], d+(t[0] != '@'))

    assert project(body, 0) == spec[1]


def mutations():
    counts, operands = Counter(), {}
    first = app(lam(E, x), E)
    for domains, outputs, args in (
        ((E,), (x,), (first,)),
        ((E,), (app(y, x),), (C,)),
        ((E, E), (x, y), (first, C)),
        ((E, E), (x, app(z, y, x)), (C, first)),
        ((C, E), (y, app(y, x)), (lam(E, x), first)),
        ((ID_TYPE, E), (app(y, ID_TYPE, ID), app(y, E, x)), (ID, C)),
    ):
        spec = machine(domains, outputs)
        m = len(args)
        for i in range(3):
            read_transition(spec, i)
            anchor = stage(spec, i)
            assert anchor in ref['steps'](loop(spec[1], i, result=spec[0]))
            f, b = map(nf, anchor[1:])
            assert (f, b) == tuple(map(normal, anchor[1:]))
            assert operands.setdefault(b, i) == i
            path = list(frames(spec, i, args))
            # Endpoints of steps after the suspension opens, including
            # contraction of the last binder to the next stage.
            choices = set(path[-(m+1):])
            for t in path[-(m+1):-1]:
                choices.update(ref['steps'](t))
            for t in path[:-1]:
                counts['prefixes'] += 1
                ns = set(steps(t))
                assert ns == set(ref['steps'](t))
                for u in ns:
                    if u in choices:
                        counts['opened'] += 1
                        continue
                    v, actual = split(u, m)
                    assert v[0] == '@' and tuple(map(nf, v[1:])) == (f, b)
                    assert tuple(map(nf, actual)) == tuple(map(nf, args))
                    counts['suspended'] += 1
    return counts


def graphs():
    """Two starts in the same transition graph, with different stage offsets."""
    stats = Counter()
    for n in range(1, 5):
        a, ps = selectors(n)
        for f in product(range(n), repeat=n):
            term = app(x, a, *(ps[j] for j in f))
            assert normal(term) == term
            # Replay the open iterations on a shared variable instead of W.
            levels = [ps]
            for _ in range(2 + n*n):
                levels.append(tuple(normal(under(term, v)) for v in levels[-1]))
            for i, j, gap in product(range(n), range(n), range(3)):
                # First side starts at stage 0, second at stage gap.
                p, q = i, j
                for _ in range(gap):
                    p = f[p]
                seen = set()
                while p != q and (p, q) not in seen:
                    seen.add((p, q))
                    p, q = f[p], f[q]
                first = next((k for k in range(n*n+1)
                              if levels[k+gap][i] == levels[k][j]), None)
                assert first == (len(seen) if p == q else None)
                stats['meet' if p == q else 'repeat'] += 1
                if gap and (p == q) != (levels[gap][i] == ps[j]):
                    stats['after_offset'] += 1
            stats['graphs'] += 1
    return stats


def advance(spec, index, args):
    t = list(frames(spec, index, args))[-1]
    head, vals = split(t, len(args))
    clean = tuple(nf(v) for v in vals)
    assert clean == tuple(normal(v) for v in vals)
    return app(head, *clean), clean


def controls():
    # Same visible states forever. The two open programs disagree at x.
    keep, drop = (machine((E,), (v,)) for v in (x, E))
    assert normal(keep[1]) != normal(drop[1])
    for i in range(4):
        for s in (keep, drop):
            read_transition(s, i)
            assert advance(s, i, (E,))[1] == (E,)

    # Alternating calls meet one stage apart, never at the same start index.
    swap = machine((E, E), (x, y))
    for i in range(3):
        assert advance(swap, i, (E, C))[0] == app(stage(swap, i+1), C, E)
        assert advance(swap, i, (C, E))[0] == app(stage(swap, i+1), E, C)

    # A later call can erase an ill-typed input. An erased output redex
    # also need not be typable as written. Neither example is a D seed.
    bad = app(E, E)
    recover = machine((E,), (app(lam(E, E), bad),))
    q = WithJoins(1, [3])
    for s in (drop, recover):
        assert q.ep((), app(stage(s, 0), bad), E).no
        u, vals = advance(s, 0, (bad,))
        assert vals == (E,)
        if s == recover:
            assert u == app(stage(s, 1), E)
            assert stage(drop, 1) in ref['steps'](stage(s, 1))
            u = app(stage(drop, 1), E)
        assert q.ep((), u, E).yes
    # Unbounded head reductions of a transition subterm are irrelevant.
    for op in (app(y, x), loop(x)):
        read_transition(machine((E,), (app(y, op),)), 1)
    return dict(swaps=6, same_data=4, raw_repairs=2)


def bridge(n, batch):
    a, ps = selectors(n)
    s = machine((a,), (app(x, a, *ps[1:], ps[-1]),))
    left, right = (app(stage(s, 0), t) for t in (ps[0], ps[-1]))
    task = probe(left, right)
    direct = batch.ep((), task, E)
    # Supply only a checked join. Each side takes real steps to the same
    # stage before any use of the extra comparison below.
    ends = []
    for idx in (0, n-1):
        state = (ps[idx],)
        for i in range(n-1):
            t, state = advance(s, i, state)
        ends.append(t)
    assert ends[0] == ends[1]

    class Checked(WithJoins):
        def agree(self, t, u):
            if (t, u) in ((left, right), (right, left)):
                return True
            return super().agree(t, u)

    replay = Checked(batch.n, batch.codes, cap=batch.cap, queries=batch.queries)
    for t in (left, right, task):
        assert replay.ep((), t, E).yes == batch.all
    return dict(original_unknown=direct.unknown.bit_count(), joined=len(batch.codes))


def transitions(n):
    # Under v:D, g:e→e→e, a:e, b:e. Under a fresh v' the call is
    # g a b or another expression containing g, a, b and t(v').
    live = dict(programs())['live']
    ab = app(w, z, y)
    for data in (ab, app(w, live, y), app(w, ab, live), arr(ab, app(w, y, live))):
        for j in range(n):
            r = ('s', j)
            # The body of the predicate sees v,g,a,b,s,p,d. s has index 2.
            k = arr(arr(r, lift(under(data, CAST))), E)
            f = lam(D, arr(E, data))
            call = app(('v', 6), z, D, lift(f, 3), I, E)
            out = pi(J, pi(k, app(x, lam(r, call))))
            yield machine((E, E), (x, out))


def search(n):
    codes = [i for i in tables(n) if n > 2 or i & 17 == 17]
    q = WithJoins(n, codes, cap=64, queries=40000)
    counts = Counter(bridge(n, q))
    for spec in transitions(n):
        q.clear()
        result, op = spec
        read_transition(spec, 0)
        m = app(stage(spec, 0), E, C)
        source = q.ep((D,), m, E)
        counts['tables'] += len(codes)
        counts['unknown'] += source.unknown.bit_count()
        counts['source'] += source.yes.bit_count()
        # Check the open operator at L, both endpoints of the fixed
        # declaration test, and the two corresponding full calls.
        for ctx, t, target in (
            ((result, D), op, result),
            ((result, Y), op, result),
            ((result,), under(lam(result, op), I)[2], result),
            ((Y,), m, E),
            ((), under(m, I), E),
        ):
            r = q.ep(ctx, t, target)
            missing = source.yes & ~r.yes
            if missing:
                bit = missing & -missing
                raise AssertionError(('inspect', n, codes[bit.bit_length()-1],
                                      counts['tables'], bool(r.unknown & bit)))
            counts['hits'] += (r.yes & source.yes).bit_count()
    return counts


def constant_state(n):
    """The fixed call uses k and p only. No occurrence of t in its syntax."""
    boolean, (_, off) = selectors(2)
    # Under k,p,g,u,a before the extra d, the indices of p,k,u are 3,4,1.
    def output(p, k, u):
        return app(p, u, lam(E, app(lift(k), lift(u), E)))

    arg = output(x, y, off)
    spec = machine((boolean, E), (off, output(w, ('v', 4), y)))
    args = (off, arg)
    assert nf(arg) == arg and nf(spec[1]) == spec[1]
    for i in range(3):
        assert list(frames(spec, i, args))[-1] == app(stage(spec, i+1), *args)
    term = app(stage(spec, 0), *args)
    q = WithJoins(n, [i for i in tables(n) if n > 2 or i & 17 == 17],
                  cap=64, queries=40000)
    counts = Counter()
    for _, t in programs():
        # In the suspended type under u,v substitute v via the caller.
        b = lam(D, arr(E, app(y, E, t, E)))
        before, after = (pi(boolean, app(b, v)) for v in (CAST, I))
        assert after in ref['steps'](before)
        p = pi(boolean, arr(arr(E, app(x, E, under(t, CAST), E)), E))
        for ty in (before, after):
            ctx = p, ty
            for a, target in ((off, boolean), (arg, E), (term, E)):
                d = q.ep(ctx, a, target)
                if d.yes != q.all:
                    bit = (q.all & ~d.yes) & -(q.all & ~d.yes)
                    raise AssertionError(('constant state', n, q.codes[bit.bit_length()-1],
                                          ty == before, a == term, bool(d.unknown & bit)))
                counts['hits'] += d.yes.bit_count()
            q.clear()
        counts['pairs'] += len(q.codes)
    return counts


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    print(json.dumps(dict(controls=controls(), mutations=mutations(), graphs=graphs(),
                          fixed={n: constant_state(n) for n in (2, 3, 4)},
                          tables={n: search(n) for n in (2, 3, 4)}), sort_keys=True))
