"""Transfer active C018 calls to finite open terms. See notes/route-a-active.md."""
from collections import Counter
from functools import cache
from itertools import product
from random import Random
from unittest.mock import patch

from audit import Literal, ref
from beta import inst, lift, steps
from checker import Batch, check_term, relations, support
from colours import pack
from dependency import CAST, I, J, Y
from feedback import nf, parts, run
from loops import S as E, app, arr, lam, pi, power, w, x, y, z

# Alpha is a placeholder replaced by a fresh variable under all binders.
MARK = ('s', -1)
BASE = {(0, 0), (0, 0, 0)}
H = pi(E, arr(x, x))
ID = lam(E, lam(x, x))
BIT = arr(E, arr(E, E))
TRUE, FALSE = lam(E, lam(E, y)), lam(E, lam(E, x))


@cache
def bind(t, depth=0):
    if len(t) == 2:
        return ('v', depth) if t == MARK else t
    return t[0], bind(t[1], depth), bind(t[2], depth+(t[0] != '@'))


@cache
def stage(g, i, result=None):
    # g sees the recursive variable, then the outer context.
    # C018 with a new first argument on U. Leave MARK constant during assembly.
    if result is None:
        result = arr(g[1], E)
    check_term(g, support(g), 4)
    check_term(result, support(result), 4)
    a, r = arr(MARK, MARK), lam(MARK, x)
    u = arr(a, pi(E, arr(arr(power(power(x)), x), power(power(x)))))
    # In the body of tau, p, f, X, dummy and t are in scope.
    leg = lam(u, app(y, app(z, app(x, r, w, z))))
    tau = lam(power(power(u)), lam(a, lam(E, lam(arr(power(power(x)), x),
              lam(power(y), app(('v', 4), leg))))))

    def sig(t):
        return app(t, r, u, tau)

    def shift(t):
        return app(tau, sig(t))

    def plus(p):
        return lam(u, app(lift(p), shift(x)))

    def step(c):
        return lam(power(u), app(lift(c), plus(x)))

    def ind(p):
        return pi(u, arr(app(sig(x), lift(p)), app(lift(p), x)))

    def diag(t):
        return pi(power(u), arr(app(sig(lift(t)), x), app(x, shift(lift(t)))))

    omega = app(tau, lam(power(u), ind(x)))
    delta = lam(u, arr(diag(x), lift(result)))
    c = lam(power(u), lam(ind(x), app(x, omega, plus(x))))
    plug = app(x, lift(delta, 3), y, step(x))
    h = lam(u, lam(app(sig(x), lift(delta)),
                   lam(diag(y), inst(lift(g, 3, 1), plug))))
    for _ in range(i):
        c, h = step(c), plus(h)
    t = bind(lift(app(c, delta, h, step(c))))
    check_term(t, 1 + max(support(result), support(g)-1), 4)
    return t


def cases():
    # v:H can activate any normal term guarded by the identity.
    yield 'id', lam(H, arr(E, app(x, E, app(y, x)))), ID
    yield 'use', lam(H, arr(E, app(app(x, H, x), E, app(y, x)))), ID
    # v:J→J is applied to the bound s:J, then to the recursive answer.
    b = pi(J, app(y, x, E, lam(E, E), app(z, y)))
    for a in (I, CAST):
        yield 'J', lam(Y, arr(E, b)), a
    yield 'keep', lam(BIT, app(x, app(y, x), E)), TRUE
    yield 'erase', lam(BIT, app(x, app(y, x), E)), FALSE


def tables():
    # All 1024 two-sort tables with 0:0 and 000.
    optional = sorted(set(relations(2)) - BASE)
    for mask in product((0, 1), repeat=len(optional)):
        yield pack(2, BASE | {p for p, bit in zip(optional, mask) if bit})


def counter():
    # No output restriction on the outer product. The raw application and
    # its unfolded version have different R sort sets.
    alt = ('s', 1)
    q = Batch(2, [pack(2, BASE | {(1, 0), (0, 0, 1)})])
    g = lam(E, arr(E, app(y, x)))
    t = stage(g, 0)
    top = run(t, 4)
    raw = app(t, E)
    assert q.ep((E,), raw, E).yes
    assert q.ep((E,), raw, alt).no
    assert q.ep((E,), app(top, E), alt).yes
    for n in range(1, 7):
        assert q.ep((arr(E, E),), app(power_at(g, n), E), alt).yes
    assert q.ep((E,), run(raw, 6), alt).yes


def systems():
    codes = list(tables())
    q = Batch(2, codes, cap=6, queries=40000)
    g = lam(BIT, app(x, app(y, TRUE), app(y, FALSE)))
    l = arr(BIT, E)
    assert q.ep((l,), g, l).yes == q.all
    for i in range(3):
        r = stage(g, i)
        for _ in range(5+2*i):
            types = q.infer((E,), r)
            assert not types.uncertain and types.types == {l: q.all}
            r = run(r, 1)
        assert r == inst(g, stage(g, i+1))
    print(len(codes), 'tables, 21 pre-contraction forms per table')


def redexes(t, path=()):
    if len(t) == 2:
        return
    if t[0] == '@' and t[1][0] == 'lam':
        yield path
    for k in (1, 2):
        yield from redexes(t[k], path+(k,))


def take(t, path):
    if not path:
        return ref['beta'](t[1][2], t[2])
    v = list(t)
    v[path[0]] = take(t[path[0]], path[1:])
    return tuple(v)


@cache
def power_at(g, n):
    return x if n == 0 else inst(g, power_at(g, n-1))


def decode(t, g, levels, n, depth=0):
    if len(t) == 2:
        assert t != ('v', depth)  # no marker outside a suspended call
        return t
    if t[0] == '@' and t[2][0] == 'lam':
        # Read only the outer annotation before identifying the index.
        b = t[2]
        if b[1] == lift(stage(g, 0)[2][1], depth):
            level = levels[nf(lift(b, -depth, depth))]
            assert level <= n
            return lift(power_at(g, n-level), depth)
    op, a, b = t
    return (op, decode(a, g, levels, n, depth),
            decode(b, g, levels, n, depth+(op != '@')))


def paths():
    rng = Random(230164)
    stats = Counter()
    for _, g, arg in cases():
        levels = {nf(stage(g, i)[2]): i for i in range(8)}
        assert len(levels) == 8
        q = Batch(1, [3], cap=6, queries=45000)
        l = arr(g[1], E)
        assert q.ep((l,), g, l).yes and q.ep((), arg, g[1]).yes
        for i in range(3):
            s = stage(g, i)
            assert run(s, 5+2*i) == inst(g, stage(g, i+1))
            # Sample a suspended call along internal contractions.
            for _ in range(7):
                assert decode(s, g, levels, i) == x
                types = q.infer((E,), s)
                assert not types.uncertain and types.types == {l: 1}
                stats['assignments'] += 1
                p = rng.choice([p for p in redexes(s) if p])
                s = take(s, p)
            m = app(s, arg)
            assert q.ep((E,), m, E).yes
            # Include copying and reduction under binders.
            if i == 1:
                m = app(lam(E, arr(x, x)), m)
            if i == 2:
                m = pi(E, lift(m))
            for _ in range(33):
                choices = list(redexes(m))
                if not choices:
                    break
                p = rng.choice(choices) if rng.randrange(3) == 0 else choices[0]
                t = take(m, p)
                a = decode(m, g, levels, 7)
                b = decode(t, g, levels, 7)
                if a == b:
                    stats['same'] += 1
                else:
                    assert b in steps(a)
                    stats['beta'] += 1
                m = t
    print('Sampled paths:', dict(stats))


def selector(size):
    a, terms = E, [('v', size-i-1) for i in range(size)]
    for _ in range(size):
        a = arr(E, a)
        terms = [lam(E, u) for u in terms]
    return a, terms


def machine(a, terms, f):
    return lam(a, app(x, *(app(y, terms[j]) for j in f)))


def probe(s, t):
    # h:ΠX:e.X, k:t→e, seek k (h s) : e.
    return pi(pi(E, x), pi(arr(lift(t), E), app(x, app(y, lift(s, 2)))))


def meet(f, i, j):
    seen = set()
    while i != j:
        if (i, j) in seen:
            return None
        seen.add((i, j))
        i, j = f[i], f[j]
    return len(seen)


def graphs():
    stats = Counter()
    lit = Literal(1, 3)
    for size in range(1, 5):
        a, ts = selector(size)
        l = arr(a, E)
        for f in product(range(size), repeat=size):
            g = machine(a, ts, f)
            assert lit.ep((l,), g, l)
            names = [x]
            for _ in range(size):
                names.append(nf(inst(g, names[-1])))
            paths = [[nf(app(b, t)) for b in names] for t in ts]
            for i, j in product(range(size), repeat=2):
                d = meet(f, i, j)
                stats[str(d)] += 1
                for n, (s, t) in enumerate(zip(paths[i], paths[j])):
                    assert lit.ep((l,), probe(s, t), E) == (d is not None and n >= d)
    print('Ordered pairs by first common stage:', dict(stats))


def concrete():
    counts = Counter()
    for size in range(1, 5):
        a, ts = selector(size)
        for f in product(range(size), repeat=size):
            g = machine(a, ts, f)
            # Contract on a fresh tail first. Substitution then gives
            # the path with the actual stage in each of its copies.
            for i, j in enumerate(f):
                assert run(app(g, ts[i]), 1+size) == app(x, ts[j])
                counts['open transitions'] += 1
        for last in (size-1, 0):  # chain and cycle coincide for one state
            f = (*range(1, size), last)
            g = machine(a, ts, f)
            t = stage(g, 0)
            assert run(t, 5) == inst(g, stage(g, 1))
            for i, j in enumerate(f):
                assert run(app(t, ts[i]), 6+size) == app(stage(g, 1), ts[j])
                counts['raw transitions'] += 1
            q = Batch(1, [3], queries=5000)
            d = meet(f, 0, size-1)
            test = q.ep((E,), probe(app(t, ts[0]), app(t, ts[-1])), E)
            if test.unknown:
                counts['unknown_positive' if d is not None else 'unknown_negative'] += 1
            else:
                assert bool(test.yes) == (d is not None)
                counts['decided'] += 1
            # Directly witness the positive join without blind head search.
            if d is not None:
                u, v = app(t, ts[0]), app(t, ts[-1])
                with patch('beta.MAX_NODES', 120000):
                    for n in range(d):
                        u, v = (run(z, 6+size+2*n) for z in (u, v))
                assert u == v
    print('Actual loops:', dict(counts))


def normalize_call(t):
    # Reduce within each operand only. Never contract the outer spine.
    return app(*(nf(p) for p in parts(t)))


def check_return(g, t, expected, depth=0):
    # Follow the given operator to each occurrence of its recursive input.
    if g == ('v', depth):
        assert normalize_call(t) == lift(expected, depth)
    elif len(g) == 2:
        assert g == t
    else:
        assert g[0] == t[0]
        check_return(g[1], t[1], expected, depth)
        check_return(g[2], t[2], expected, depth + (g[0] != '@'))


def controls():
    # A caller that secretly has access to the same marker can construct
    # a second copy of W. Expanding just one copy then breaks conversion.
    g = lam(H, app(x, E, arr(E, app(y, x))))
    l = arr(H, E)
    q = Batch(1, [3], cap=6, queries=45000)
    rhs = app(stage(g, 0), ID)
    assert q.ep((E,), probe(rhs, rhs), E).yes
    for i in range(6):
        lhs = app(power_at(g, i), ID)
        assert q.ep((l, E), probe(lhs, lift(rhs)), E).no
        assert run(app(stage(g, i), ID), 8+2*i) == arr(E, app(stage(g, i+1), ID))

    # Check the normal components separately, leaving the application intact.
    count = 0
    for op in [g, *(b for _, b, _ in cases())]:
        assert nf(op) == op
        l = arr(op[1], E)
        for n in range(4):
            t = stage(op, n)
            u = normalize_call(t)
            assert q.ep((E,), u, l).yes
            assert decode(u, op, {nf(t[2]): n}, n) == x
            check_return(op, run(u, 5), normalize_call(stage(op, n+1)))
            count += 1
    print('Checked six marker leaks and', count, 'normalized calls and returns')


if __name__ == '__main__':
    counter()
    systems()
    paths()
    graphs()
    concrete()
    controls()
