"""Search for loss after erasing a single identity directly in a lambda body."""
from collections import Counter
from functools import cache, reduce
from itertools import product
from operator import or_

from audit import Literal, ref
from beta import head_step, lift
from checker import Batch, check_term
from colours import entries, pack, sort
from hunt import tables
from loops import S, app, arr, lam, loop, pi, x, y, z


def complete(n, facts):
    pairs = {t[:2] for t in facts if len(t) == 3}
    return facts | {(a, b, n) for a, b in product(range(n + 1), repeat=2)
                    if (a, b) not in pairs}


def one_gap():
    # 2 and 3 have no outgoing axioms. The only hole is the pair {2,3}.
    return {(0, 0), (0, 1), (1, 3)} | {
        (a, b, 2 if 3 in (a, b) and 1 not in (a, b) else int(a == b == 1))
        for a, b in product(range(4), repeat=2) if {a, b} != {2, 3}}


def controls():
    # Completing the table need not preserve typability at the written term.
    f = one_gap()
    old = Literal(4, pack(4, f))
    new = Literal(5, pack(5, complete(4, f)))
    u = sort(1)
    h = arr(u, u)
    e = app(lam(h, S), lam(u, x))
    assert old.types((), h) == {sort(2)}
    assert old.types((), e) == {S} and new.types((), e) == {S, u}
    assert ref['closure'](e) == {e, S} and old.types((), S) == {S, u}
    # Restoring a sort may also require reducing an assigned domain.
    a = app(lam(S, x), S)
    ctx = (('v', 1), ('v', 1), u, S)
    spec = entries(2, 359)
    old = Literal(2, 359)
    new = Literal(3, pack(3, complete(2, spec)))
    v = ('v', 2)
    m = lam(v, lam(a, S))
    rigid = arr(v, arr(a, u))
    repaired = arr(v, arr(S, u))
    assert old.ep(ctx, m, repaired) and not old.ep(ctx, m, rigid)
    assert new.types(ctx, rigid) == {sort(2)} and new.ep(ctx, m, rigid)
    assert not old.types(ctx, rigid)

    # Dropping absorption would spoil the comparison even at a normal product.
    p = {(0, 0), (1, 1), (0, 0, 0)}
    t = arr(arr(S, u), S)
    # Add a second axiom to retain an old typing of the inner product.
    p.add((1, 0))
    q = complete(2, p)
    assert Literal(2, pack(2, p)).types((), t) == {S}
    assert Literal(3, pack(3, q)).types((), t) == {S, sort(2)}
    q.add((2, 0, 1))
    assert u in Literal(3, pack(3, q)).types((), t)


def hole_codes():
    # Fix 000 and the terminal hole. Vary the other eight unordered pairs.
    pairs = [(a, b) for a in range(4) for b in range(a, 4)
             if (a, b) not in {(0, 0), (2, 3)}]
    for values in product(*[(0, 2) if b >= 2 else (0, 1) for a, b in pairs]):
        f = {(0, 0), (0, 1), (1, 3), (0, 0, 0)}
        for (a, b), c in zip(pairs, values):
            f.update(((a, b, c), (b, a, c)))
        yield pack(4, f)


def forks(path):
    # Give actual directed paths to a common reduct. x is the lambda binder.
    t, u = path[-1], sort(1)
    hide = app(lam(u, x), t)
    delay = app(lam(S, x), path[0])
    yield path, [t]
    yield path, [hide, t]
    yield [delay, *path], [hide, t]
    yield [hide, t], [delay, *path]
    yield ([arr(w, hide) for w in path] + [arr(t, t)],
           [arr(hide, w) for w in path] + [arr(t, t)])
    yield [arr(w, x) for w in path], [arr(hide, x), arr(t, x)]
    yield [arr(x, w) for w in path], [arr(x, hide), arr(x, t)]


def paths():
    p = arr(S, S)
    yield 'finite', [app(lam(S, x), p), p]
    for name, op in [('left', lambda v: arr(v, S)),
                     ('right', lambda v: arr(S, v)),
                     ('copy', lambda v: arr(v, v))]:
        path = [loop(op(x))]
        for _ in range(6):
            path.append(head_step(path[-1], ref['beta']))
        assert path[-1] == op(loop(op(x), 1))
        yield name, path


def demand(d, a, left, right, wrap):
    # h is oldest. The optional extra argument avoids forming 3 against 2
    # at the declaration of h. Both fields may refer to the bound x.
    h = pi(d, arr(S, arr(sort(1), x))) if wrap else pi(d, x)
    ctx = (arr(pi(a, right), S), h)
    b = app(z, left, S) if wrap else app(z, left)
    before = app(x, lam(a, app(lam(right, x), b)))
    after = app(x, lam(a, b))
    return ctx, before, after


def scan(n, codes, finite, audit=False):
    batch = Batch(n, codes, cap=24, queries=60000)
    out = Counter(incomplete_sources=0, unresolved=0)
    diag = batch.all
    for i in range(n):
        diag &= reduce(or_, batch.rules[i, i])
    if not finite:
        diag &= batch.mask[0, 0] & batch.mask[0, 0, 0]
    out['tables'] = diag.bit_count()

    # All syntax children need their own R typing, even arguments of erasers.
    # Intersect this necessary condition through the raw term before propagating
    # a checker cutoff. All these tests are conditional on a valid context.
    @cache
    def possible(ctx, t):
        ans = batch.infer(ctx, t)
        if not ans.uncertain or len(t) == 2:
            return ans.some() | ans.uncertain
        op, a, b = t
        other = ctx if op == '@' else (a,) + ctx
        return ans.some() | (ans.uncertain & possible(ctx, a) & possible(other, b))

    @cache
    def upper(ctx, t, goal):
        s = batch.sorts(ctx, t)
        known = s.types.get(goal, 0)
        if not s.uncertain:
            return known
        if t[0] == 'pi':
            _, a, b = t
            allowed = reduce(or_, (upper(ctx, a, i) & upper((a,) + ctx, b, j)
                                   & batch.mask[i, j, goal]
                                   for i, j in product(range(n), repeat=2)))
        else:
            allowed = batch.all
        return known | (s.uncertain & possible(ctx, t) & allowed)

    # Regardless of the diagonal filter, any R sort at a closed product
    # gives that literal D sort after one internal step. Test every such edge
    # in both exhibited paths, even when the consumer already recovered.
    seen = set()

    def edge(p, q):
        if (p, q) in seen:
            return
        seen.add((p, q))
        assert q in ref['steps'](p)
        src, dst = batch.sorts((), p), batch.sorts((), q)
        out['edges'] += 1
        if src.uncertain:
            for g in range(n):
                got = dst.types.get(g, 0)
                unknown = upper((), p, g) & ~src.types.get(g, 0)
                out['incomplete_sources'] += unknown.bit_count()
                out['unresolved'] += (unknown & ~got).bit_count()
        for goal, ok in src.types.items():
            got = dst.types.get(goal, 0)
            out['exact'] += ok.bit_count()
            out['exact_unknown'] += (ok & ~got & dst.uncertain).bit_count()
            if bad := ok & ~(got | dst.uncertain):
                k = (bad & -bad).bit_length() - 1
                raise ValueError(('replay literal loss', n, codes[k], goal, p, q))

    for name, path in paths():
        if (name == 'finite') != finite:
            continue
        for lpath, rpath in forks(path):
            assert lpath[-1] == rpath[-1]
            for branch in (lpath, rpath):
                for p, q in zip(branch, branch[1:]):
                    assert q in ref['steps'](p)
            for wrap, j, i in product((False, True), range(n), range(n)):
                d, a = sort(j), sort(i)
                field = [arr(sort(1), w) if wrap else w for w in lpath]
                right = arr(sort(1), rpath[0]) if wrap else rpath[0]
                if j == 0:  # d is absent from the products.
                    for branch in (lpath, rpath):
                        terms = [pi(a, arr(sort(1), t) if wrap else t) for t in branch]
                        for p, q in zip(terms, terms[1:]):
                            edge(p, q)
                ctx, src, dst = demand(d, a, lpath[0], right, wrap)
                for term in (src, dst):
                    check_term(term, 2, n)
                assert dst in ref['steps'](src)
                valid, unk = batch.valid(ctx)
                assert not (unk & diag & ~valid), (n, name, (unk & diag & ~valid).bit_count())
                arg = batch.sorts((a,), lpath[0])
                assert not (arg.uncertain & diag)
                eligible = diag & valid & arg.types.get(j, 0)
                # With all diagonals defined, validity supplies the body
                # type's sort and licenses its identity. See the note.
                if wrap:
                    eligible &= batch.mask[0, 0]
                out['trials'] += out['tables']
                out['typed'] += eligible.bit_count()
                need = eligible
                # Only positive witnesses along this particular path count.
                for depth, term in enumerate(field):
                    result = batch.sorts((), pi(a, term))
                    ready = result.some()
                    if not depth:
                        out['must_change'] += (need & ~ready & ~result.uncertain).bit_count()
                        out['raw_unknown'] += (need & ~ready & result.uncertain).bit_count()
                    out['repaired'] += (need & ready).bit_count()
                    if need & ready:
                        out['max_path_used'] = max(out['max_path_used'], depth)
                    need &= ~ready
                    if not need:
                        break
                if need:
                    k = (need & -need).bit_length() - 1
                    raise ValueError(('UNKNOWN beyond paths', n, codes[k], name, ctx, src))
                if audit:
                    for k in [19, 359, 1059, 1563, 2169, 3193, 4095]:
                        if not (diag >> k & 1):
                            continue
                        t = Literal(n, codes[k])
                        assert t.ep(ctx, src, S) == bool(eligible >> k & 1)
                        if eligible >> k & 1:
                            assert t.ep(ctx, dst, S)
                        t.types.cache_clear()
                        out['audited_sources'] += 1
                        out['audited_targets'] += eligible >> k & 1
    assert out['typed'] == out['repaired']
    assert not (out['exact_unknown'] or out['unresolved'])
    return dict(out)


def stress():
    u, f = sort(1), one_gap()
    old = Batch(4, [pack(4, f)], cap=8)
    inf = Batch(5, [pack(5, complete(4, f))], cap=8)
    h = pi(S, arr(u, x))
    for i in range(4):
        w = loop(arr(x, x), i)
        m = lam(u, app(y, w))
        raw = arr(u, arr(u, w))
        assert old.ep((), w, S).yes
        assert inf.ep((h,), m, raw).yes and inf.ep((), raw, sort(4)).yes
        assert old.valid((h,)) == (1, 0)
        assert not old.sorts((), raw).some() and not old.sorts((), raw).uncertain
        for _ in range(6 + 2*i):
            w = head_step(w, ref['beta'])
        v = loop(arr(x, x), i+1)
        assert w == arr(v, v)

    w = loop(arr(x, x))
    # q : 0 -> 1 in the oldest slot. q W survives every contraction.
    ident = app(lam(S, x), S)
    r, s = ident, S
    totals = Counter()
    for depth in range(6):
        left = arr(r, app(x, w))
        final = arr(s, app(x, w))
        raw = arr(u, arr(u, left))
        right = app(lam(S, x), arr(u, final))
        ctx = (lift(arr(arr(u, right), S)), h, arr(S, u))
        body = app(z, lift(left, 3))
        before = app(x, lam(u, app(lam(lift(right, 3), x), body)))
        after = app(x, lam(u, body))
        assert after in ref['steps'](before)
        assert old.ep(ctx, before, S).yes and inf.ep(ctx, after, S).yes
        rsorts = old.sorts(ctx[2:], raw)
        assert not (rsorts.some() | rsorts.uncertain)
        assert inf.sorts(ctx[2:], raw).types == {4: 1}
        assert old.ep(ctx[2:], left, S).yes
        # Check the actual beta steps in the assignment under both binders.
        t = raw
        for _ in range(2 ** depth):
            t = next(ref['steps'](t))
        assert t == arr(u, arr(u, final))
        assert old.sorts(ctx[2:], t).types.get(2)
        result = old.ep(ctx, after, S)
        assert not result.no
        totals['cap8_unknown'] += result.unknown
        totals['paths'] += 1
        totals['longest'] = 2 ** depth
        r, s = arr(r, r), arr(s, s)
    return dict(totals)


if __name__ == '__main__':
    controls()
    print('Completion controls passed. Stress test', stress())
    total = Counter()
    groups = [(i, tables(i), b) for i in (2, 3, 4) for b in (True, False)]
    groups.append((4, tuple(hole_codes()), False))
    for n, codes, finite in groups:
        row = scan(n, codes, finite, n == 2 and finite)
        print(n, 'finite' if finite else 'loops', row)
        total.update({k: row[k] for k in (
            'trials', 'typed', 'must_change', 'repaired', 'edges', 'exact',
            'exact_unknown', 'incomplete_sources', 'unresolved')})
    print('Total', dict(total))
