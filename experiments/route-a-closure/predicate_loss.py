"""Try to lose a typing in a recursive selector. See notes/route-a-predicate-loss.md."""
from collections import Counter
from functools import cache
from itertools import product
import json

from audit import Literal, ref
from beta import head_step, inst, lift
from calls import delayed, setup
from checker import Batch, check_term
from dependency import D, I, Y, programs
from feedback import fill, nf, parts, run
from functions import develop
from loops import S as E, app, arr, lam, loop, pi, x, y, z


@cache
def selectors(n):
    """H = ΠX:e. X → … → X. The choices p_j use zero-based indices."""
    assert n > 0
    domain, ps = x, [('v', n - 1 - j) for j in range(n)]
    for i in range(n):
        domain = arr(x, domain)
        ps = [lam(('v', n - 1 - i), p) for p in ps]
    return pi(E, domain), tuple(lam(E, p) for p in ps)


def observation(t):
    # Πz:(e→e). z t. Any R sort on this product requires exactly t:e.
    return pi(arr(E, E), app(x, lift(t)))


def controller(edges, labels):
    """G under g:K. Each label is a predicate in the original context."""
    n = len(edges)
    h, ps = selectors(n)
    k = arr(h, E)
    phi = lam(h, app(x, h, *(ps[j] for j in edges)))
    # Under g,h,u the recursive function is z. h selects a branch
    # at K and is then passed to that branch as its argument u.
    arms = [lam(h, arr(observation(app(lift(b, 3), x)),
                       app(z, app(phi, x)))) for b in labels]
    return k, phi, lam(h, app(x, k, *arms, x))


def under(t, arg):
    u = inst(t, arg)
    assert u == ref['beta'](t, arg)
    return u


def expose(t, limit):
    for i in range(limit + 1):
        nxt = head_step(t)
        assert nxt == head_step(t, ref['beta'])
        if nxt is None:
            return t, i
        t = nxt
    raise AssertionError('unfinished head path')


@cache
def pieces(i, p):
    # Normalize the fixed parts alone, with the open body g.
    return tuple(nf(t) for t in parts(loop(x, index=i, result=p)))


def cell(i, p, g):
    c, delta, h, sc = pieces(i, p)
    u = h[2][2][2]
    assert u[0] == '@' and develop(u) == u
    return app(c, delta, fill(h, under(lift(g, 3, 1), u)), sc)


def check_cell(i, p, g):
    """Verify d N_i(G) ↠ (dG)[N_{i+1}(dG)] without normalizing G."""
    c, delta, h, sc = pieces(i, p)
    dg = develop(g)
    nxt = cell(i+1, p, dg)
    h1 = parts(nxt)[2]
    t = cell(i, p, g)
    f, omega, shift, k = parts(run(develop(t), 1))
    assert f == parts(cell(i, p, dg))[2] and k == sc
    # Normalize just the fresh handler's binders after precomposition.
    assert shift[0] == 'lam' and shift[2][1] == lift(f)
    body = head_step(shift[2], ref['beta'])
    assert body[2][2] == h1[2][2][2]
    assert nf(fill(lam(shift[1], body), x)) == fill(h1, x)
    payload = run(app(h, omega, h1, k), 3)
    # The full tree may exceed the searcher's node cap. Instantiate the
    # three displayed binders directly with both substitution algorithms.
    result = f
    for a in (omega, h1, k):
        assert result[0] == 'lam'
        result = under(result[2], a)
    assert result == under(dg, payload)
    assert parts(payload)[:3] == (sc, delta, h1)
    assert nf(payload[2]) == parts(nxt)[3]
    assert under(dg, app(sc, delta, h1, nf(payload[2]))) == inst(dg, nxt)
    return t

def generic(n, q):
    """Check specialization with reducible annotations and functional data."""
    h, ps = selectors(n)
    X = ('v', n)
    xs = tuple(('v', i) for i in reversed(range(n)))
    ann = app(lam(E, x), X)
    body = app(lam(ann, x), xs[-1])
    for v in xs:
        body = lam(v, body)
    f = lam(E, body)
    lit = Literal(1, 3)
    assert lit.ep((), f, h)
    a = app(lam(E, x), h)
    data = tuple(app(lam(h, x), p) for p in ps)
    assert all(lit.ep((), v, a) for v in data)

    def specialize(m, values):
        for v in reversed(values):
            m = under(m, v)
        return m

    count = 0
    for t in (*ps, f):
        m = app(t, X, *xs)
        values = (a, *data)
        r = specialize(m, values)
        assert q.ep((), r, a).yes == q.all
        for _ in range(n+4):
            m, values = develop(m), tuple(map(develop, values))
            r = develop(r)
            assert r == specialize(m, values)
            count += 1
        assert r in ps
    # A genuine call at the generic variable breaks the equality.
    assert develop(under(app(x, E), lam(E, x))) != under(develop(app(x, E)), lam(E, x))
    return count


def trials():
    totals = Counter()
    q = Batch(2, [c for c in range(4096) if c & 17 == 17], cap=5, queries=60000)
    lit = Literal(1, 3)
    for n in range(1, 5):
        h, ps = selectors(n)
        totals['development_checks'] += generic(n, q)
        # Force a higher-order data argument, including I H I at n=1.
        for p in ps:
            t = app(p, h, *ps)
            assert expose(t, n+1) == (p, n+1)
            assert h in lit.types((), t)
            assert q.infer((), t).types.get(h) == q.all
        g = app(x, h, *(x,) * n)
        for i in range(3):
            t = check_cell(i, h, g)
            assert q.infer((), t).types.get(h) == q.all
            totals['self_cells'] += 1
        labs = [('v', j) for j in range(n)]
        for edges in product(range(n), repeat=n):
            k, phi, g = controller(edges, labs)
            ctx = (k,) * n
            env = (k,) + ctx
            check_term(g, len(env), 2)
            assert q.valid(env)[0] == q.all
            assert q.infer(env, g).types.get(k) == q.all
            totals['maps'] += 1
            if edges == tuple(range(n)):
                for i in range(3):
                    t = check_cell(i, k, g)
                    assert q.infer(ctx, t).types.get(k) == q.all
                    for p in ps:
                        assert q.ep(ctx, app(t, p), E).yes == q.all
                    totals['predicate_cells'] += 1
            if edges == tuple((j+1) % n for j in range(n)):
                for i in range(3):
                    t = loop(g, index=i, result=k)
                    nxt = loop(g, index=i+1, result=k)
                    for j, p in enumerate(ps):
                        r, count = expose(app(t, p), 9+2*i+n)
                        assert count == 9+2*i+n
                        assert r == arr(observation(app(labs[j], p)),
                                        app(nxt, app(phi, p)))
                        totals['raw_unfoldings'] += 1
            # Read the next index from the actual contraction, not the table.
            seen = []
            for j, p in enumerate(ps):
                r, count = expose(app(g, p), n+3)
                assert count == n+3
                assert r == arr(observation(app(lift(labs[j]), p)), app(x, app(phi, p)))
                v, count = expose(r[2][2], n+2)
                assert count == n+2
                seen.append(ps.index(v))
                assert q.ep(env, app(g, p), E).yes == q.all
                totals['starts'] += 1
            assert tuple(seen) == edges
            # Compare eventual visits with propagation of every set of
            # hypothetical failed diagonal entries. No failure is presumed.
            for mask in range(1 << n):
                flags = [bool(mask >> j & 1) for j in range(n)]
                closure = flags[:]
                for _ in range(n):
                    closure = [b or closure[s] for b, s in zip(flags, edges)]
                for j in range(n):
                    visited = set()
                    current = j
                    while current not in visited:
                        visited.add(current)
                        current = seen[current]
                    assert closure[j] == any(flags[r] for r in visited)
                    totals['orbit_checks'] += 1
            if n <= 2:
                cut = x
                for _ in range(3):
                    prev = cut
                    cut = under(lift(g, 1, 1), prev)
                    for j, p in enumerate(ps):
                        r, count = expose(app(cut, p), n+3)
                        assert r == arr(observation(app(lift(labs[j]), p)),
                                        app(prev, app(phi, p)))
                        assert q.ep(env, app(cut, p), E).yes == q.all
                        totals['cut_checks'] += 1
        q.clear()
    # Negative control: an unselected ill-typed arm can be erased.
    # This input has no ordinary typing and cannot witness EP failure.
    h, ps = selectors(2)
    k, _, g = controller((0, 1), (lam(h, E), lam(h, app(E, E))))
    assert not lit.types((k,), g)
    for j, p in enumerate(ps):
        r, _ = expose(app(g, p), 5)
        assert not lit.ep((k,), app(g, p), E)
        assert lit.ep((k,), r, E) == (j == 0)
    totals['tables'] = len(q.codes)
    return totals

@cache
def size(t):
    return 1 if len(t) == 2 else 1 + size(t[1]) + size(t[2])


def smaller():
    """Test both smaller terms at the old declaration and both C106 changes."""
    h, (p,) = selectors(1)
    q = Batch(2, [c for c in range(4096) if c & 17 == 17], cap=5, queries=60000)
    counts = Counter()
    for name, b in programs():
        label = lam(h, app(x, E, lift(b)))
        k, _, g = controller((0,), (label,))
        original = app(loop(g, result=k), p)
        arm = app(lift(label), x)
        generic = pi(h, observation(arm))
        selected = app(lam(h, arm), p)
        assert max(size(generic), size(selected)) < size(original)
        for m in (generic, selected, original):
            assert q.ep((D,), m, E).yes == q.all
            assert q.ep((Y,), m, E).yes == q.all
            assert q.ep((), under(m, I), E).yes == q.all
        counts[name] += 1
        q.clear()
    return counts


def delays():
    out = Counter()
    h, (p,) = selectors(1)
    for tail in (E, loop(arr(x, x))):
        for n in (0, 1, 2, 4, 8, 16):
            ctx, b, _, _ = delayed(n, tail)
            # b(y) in the type argument's data slot. The identity returns it.
            label = lam(h, app(x, E, lift(b)))
            assert expose(app(label, p), 3) == (b, 3)
            k, _, g = controller((0,), (label,))
            f = setup(b)[0]
            t = check_cell(0, k, g)
            raw = loop(g, result=k)
            for d, cap in ((D, 3), (Y, 3), (Y, n+2)):
                q = Batch(2, [3193], cap=cap, queries=60000)
                env = (d,) + ctx
                assert q.valid((k,) + env)[0]
                check_term(g, len(env)+1, 2)
                checks = [q.ep(env, app(v, p), E) for v in (label, t, raw)]
                good = [q.infer(env, v) for v in (f, label, t, raw)]
                good.append(q.infer((k,) + env, g))
                if d == Y and cap == 3 and n > 3:
                    assert all(r.unknown for r in checks)
                    assert all(r.uncertain and not r.some() for r in good)
                    out['small_unknown'] += 1
                else:
                    assert all(r.yes for r in checks)
                    assert all(r.some() for r in good)
                    assert all(r.types.get(k) for r in good[1:])
            out['pairs'] += 1
    return out


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    print(json.dumps(dict(trials=trials(), delayed=delays(), smaller=smaller()), sort_keys=True))
