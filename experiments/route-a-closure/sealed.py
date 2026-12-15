"""Test finite unfoldings of marked C018 calls. See notes/route-a-sealed.md."""
from collections import Counter
from functools import cache
from random import Random

from active import BASE, E, redexes, stage, tables, take
from audit import Literal, raw, ref
from beta import inst, lift, steps
from checker import Batch, relations
from colours import pack
from feedback import nf, parts, run
from loops import app, arr, lam, loop, pi, x, y, z

ONE = ('s', 1)
L = arr(E, E)
G = lam(E, arr(E, app(y, x)))
ALL = list(tables())
MIXED = 1 << relations(2).index((0, 1, 0))
ROW = [c for c in ALL if c & MIXED]


def box(l, u):
    return app(lam(arr(E, l), app(x, E)), lam(E, lift(u)))


@cache
def cut(l, g, n):
    # l in Gamma. The operator g and the result see one extra variable.
    t = x
    for _ in range(n):
        t = box(lift(l), inst(lift(g, 1, 1), t))
    return t


def controls():
    # 11 has no product rule, although the mixed rules at 0 are present.
    bad = pack(2, BASE | {(1, 1), (0, 1, 0), (1, 0, 0)})
    q = Batch(2, [bad])
    assert q.ep((ONE,), app(lam(ONE, x), x), ONE).no
    assert q.ep((ONE,), box(ONE, x), ONE).yes
    assert q.ep((E,), stage(x, 0, ONE), ONE).yes
    # An operator with no exact R assignment at its declared result type.
    red = app(lam(E, x), E)
    assert q.infer((red,), E).types == {E: 1}
    assert q.infer((red,), cut(red, E, 1)).types == {red: 1}
    assert q.infer((E,), stage(E, 0, red)).types == {red: 1}

    # The unchanged counter rejects an extra sort. After it consumes h,
    # the partial program can have fewer sorts than its exposed body.
    q = Batch(2, ALL, cap=10, queries=60000)
    for n in (1, 2, 3):
        t = app(cut(L, G, n), E)
        assert q.ep((L,), t, ONE).no == q.all
        assert q.ep((L,), t, E).yes == q.all
        assert q.ep((L,), run(t, 2), ONE).yes.bit_count() == 458
    counts = []
    for i in range(3):
        r = stage(G, i)
        row = []
        for k in (0, i+1, i+2, 4+2*i, 5+2*i):
            t = app(run(r, k), E)
            assert q.ep((E,), t, E).yes == q.all
            d = q.ep((E,), t, ONE)
            assert not d.unknown
            row.append(d.yes.bit_count())
        assert row == [0, 0, 452, 456, 458]
        counts.append(row)
    print('Identity control:', bad, 'Extra output across phases:', counts)


def obligation(u, v):
    # h : ΠX:e.X, k : (r → (e → v)) → e,   k (λd:r.h u)
    r = ('s', 2)
    t = arr(arr(r, arr(E, v)), E)
    return pi(pi(E, x), pi(lift(t), app(x, lam(r, app(z, lift(u, 3))))))


def dependent():
    facts = BASE | {(1, 0), (2, 2), (0, 0, 1), (2, 1, 0),
                    (0, 1, 0), (0, 2, 0)}
    code = pack(3, facts)
    q = Batch(3, [code], cap=20, queries=40000)
    for n in (None, 1, 2, 3):
        ctx = (E,) if n is None else (L,)
        if n is None:
            a, b = (stage(G, j) for j in (0, 1))
        else:
            a, b = cut(L, G, n), cut(L, G, n-1)
        u, v = app(a, E), app(b, E)
        assert q.ep(ctx, u, ONE).no
        assert run(u, 6 if n is None else 3) == arr(E, v)
        assert q.ep(ctx, arr(E, v), ONE).yes
        m = obligation(u, v)
        assert q.ep(ctx, m, E).yes
        if n == 1:
            assert Literal(3, code).ep(ctx, m, E)
    print('Dependent test:', code, 'original and three cuts')


@cache
def candidates(n, depth):
    if n == 1:
        return (*raw(1, depth), ONE)
    return tuple((tag, a, b) for tag in ('pi', 'lam', '@')
                 for k in range(1, n, 2)
                 for a in candidates(k, depth)
                 for b in candidates(n-1-k, depth + (tag != '@')))


def enumerate_bodies():
    q = Batch(2, ROW, cap=10, queries=120000)
    results = Counter()
    masks = {}
    for n in (1, 3, 5):
        for g in candidates(n, 1):
            a = q.ep((E,), stage(g, 0, E), E)
            b = q.ep((E,), cut(E, g, 1), E)
            c = q.ep((E,), cut(E, g, 2), E)
            assert not (a.yes|b.yes|c.yes) & (a.no|b.no|c.no)
            assert not b.unknown and not c.unknown
            masks[g] = b.yes
            results['bodies'] += 1
            results['yes'] += (a.yes & b.yes & c.yes).bit_count()
            results['no'] += (a.no & b.no & c.no).bit_count()
            missing = a.unknown | b.unknown | c.unknown
            results['unknown'] += missing.bit_count()
            if missing:
                assert g == lam(ONE, lam(y, x)) and not b.yes
            results['table dependent'] += bool(a.yes and a.no)
    for bit, code in enumerate(ROW):
        lit = Literal(2, code)
        for g, bits in masks.items():
            assert lit.ep((E,), g, E) == bool(bits >> bit & 1)
        lit.types.cache_clear()
    print('All bodies up to five nodes:', dict(results))


def examples():
    double = app(lam(E, arr(x, x)), x)
    return [(E, x), (E, double), (E, app(lam(E, E), x)),
            (E, pi(x, app(lam(E, z), y))),
            (L, G), (L, lam(E, app(lam(E, arr(x, x)), app(y, x))))]


def read_body(u, depth=0):
    # After exposing the c binder. Abstract the full c spine before
    # descending into its operands. Neither c nor alpha may escape.
    h = u
    for _ in range(3):
        if h[0] != '@':
            break
        h = h[1]
    else:
        if h == ('v', depth):
            return h
    if len(u) == 2:
        assert u[0] != 'v' or u[1] < depth
        return u
    op, a, b = u
    return op, read_body(a, depth), read_body(b, depth + (op != '@'))


def read_next(u, template, normal, depth=0):
    if template == ('v', depth):
        assert u[0] == u[1][0] == u[1][1][0] == '@'
        assert tuple(nf(p) for p in parts(u)) == tuple(lift(p, depth) for p in normal)
    elif len(template) == 2:
        assert u == template
    else:
        assert u[0] == template[0]
        read_next(u[1], template[1], normal, depth)
        read_next(u[2], template[2], normal, depth + (u[0] != '@'))


def expose(t):
    # The function, keeping the last argument separate.
    f = t[1]
    while f[0] == '@':
        f = run(f, 1)
    assert f[0] == 'lam'
    return read_body(f[2])


def partial():
    q = Batch(2, ROW, cap=10, queries=100000)
    rng = Random(230165)
    stats = Counter()
    for l, g in examples():
        for i in (0, 1, 2):
            t = run(stage(g, i, l), i+2)
            normal = tuple(nf(p) for p in parts(stage(g, i+1, l)))
            for k in range(9):
                b = expose(t)
                assert b in ref['closure'](g)
                o = inst(lift(b, 1, 1), cut(l, g, 1))
                raw_types = q.infer((E,), t)
                sim_types = q.infer((l,), o)
                for ty, bits in raw_types.types.items():
                    assert not bits & ~sim_types.types.get(ty, 0)
                assert raw_types.types.get(l) == q.all
                stats['typed'] += 1
                stats['additional unknown'] += (raw_types.uncertain | sim_types.uncertain).bit_count()
                # Expose a lambda only if it is not already there.
                v = t
                while v[1][0] != 'lam':
                    v = run(v, 1)
                read_next(run(v, 1), b, normal)
                path = rng.choice([p for p in redexes(t) if p])
                t = take(t, path)
                after = expose(t)
                if after == b:
                    stats['same'] += 1
                else:
                    assert after in steps(b)
                    stats['step'] += 1
    print('Partial handlers:', dict(stats))


def inside():
    lit = Literal(2, pack(2, BASE | {(1, 0), (0, 0, 1)}))
    count = extra = 0
    for l, g in examples():
        t = inst(lift(g, 1, 1), cut(l, g, 1))
        for r in ref['closure'](t):
            k = box(l, r)
            assert lit.types((l,), k) == {l}
            d = ref['beta'](k[1][2], k[2])
            after = lit.types((l,), d)
            assert after <= lit.types((l,), r)
            extra += bool(after - {l})
            assert ref['beta'](d[1][2], d[2]) == r
            count += 1
    assert extra > 0
    print('Early reductions inside the outer box:', count, 'extra result after one step:', extra)


def incomparable():
    # Context a:V, g:L. Both types reduce to E, neither reduces to the other.
    l, v = app(lam(E, E), E), app(lam(E, x), E)
    assert l not in ref['closure'](v) and v not in ref['closure'](l)
    lit = Literal(1, 3)
    ctx = (l, v)
    assert lit.types(ctx, y) == {v, E}
    b = cut(l, y, 1)
    # The function keeps its exact output while only its input is reduced.
    assert arr(arr(E, E), l) in lit.types(ctx, b[1])
    assert arr(E, E) in lit.types(ctx, b[2])
    assert lit.types(ctx, b) == {l, E}
    for k in (1, 2):
        assert lit.types(ctx, run(b, k)) == {v, E}
    q = Batch(2, ROW, cap=10)
    for i in range(3):
        assert q.infer((E, v), stage(y, i, l)).types[l] == q.all
        assert q.infer(ctx, cut(l, y, i+1)).types[l] == q.all
    print('Incomparable input types:', len(ROW), 'tables, three stages and cuts')


def single_steps():
    # Every proper redex on each head prefix after h and before b.
    observations = Counter()
    for l, g in examples():
        for i in range(2):
            normal = tuple(nf(p) for p in parts(stage(g, i+1, l)))
            t = stage(g, i, l)
            for k in range(i+2, 2*i+5):
                r = run(t, k)
                assert expose(r) == g
                for path in redexes(r):
                    if not path:
                        continue
                    trial = take(r, path)
                    after = expose(trial)
                    if g == after:
                        observations['same'] += 1
                    else:
                        assert after in steps(g)
                        observations['step'] += 1
                    while trial[1][0] != 'lam':
                        trial = run(trial, 1)
                    read_next(run(trial, 1), after, normal)
    print('All single internal steps:', dict(observations))


def open_types():
    # The ordinary unmarked C018 stream generates one more product on the left.
    stream = loop(arr(x, E))
    red = app(lam(E, x), E)
    q = Batch(2, ROW, cap=10, queries=40000)
    total = 0
    for ctx, l, g in [((), stream, x), ((), E, arr(x, stream)),
                      ((E,), x, x), ((x, E), y, y), ((E,), E, arr(x, y)),
                      ((), red, E)]:
        for i in range(3):
            t = stage(g, i, l)
            assert run(t, 5+2*i) == inst(lift(g, 1, 1), stage(g, i+1, l))
            assert q.valid((E,)+ctx) == (q.all, 0)
            assert q.valid((l,)+ctx) == (q.all, 0)
            for v, a in [(t, E), (cut(l, g, i+1), l)]:
                assert q.infer((a,)+ctx, v).types[lift(l)] == q.all
                total += 1
    # Sort 2 used to be the private placeholder. Check both high sorts as data.
    a, b = ('s', 2), ('s', 3)
    g = arr(a, x)
    facts = BASE | {(0, j, 0) for j in range(4)} | {(2, 2), (3, 3), (2, 3, 3)}
    q = Batch(4, [pack(4, facts)], cap=10)
    for i in range(3):
        t = stage(g, i, b)
        assert run(t, 5+2*i) == arr(a, stage(g, i+1, b))
        assert q.ep((E,), t, b).yes
        assert q.ep((b,), cut(b, g, i+1), b).yes
    print('Open or reducible data:', total, 'tests per table, six four-sort controls')


if __name__ == '__main__':
    controls()
    dependent()
    enumerate_bodies()
    inside()
    partial()
    open_types()
    incomparable()
    single_steps()
