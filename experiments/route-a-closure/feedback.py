"""Try to make a call force a smaller proof on its recursive tail."""
from collections import Counter
from functools import cache
from itertools import product

from audit import Literal, ref
from beta import head_step, inst, lift, steps
from checker import Batch, Decision, check_term, support
from colours import pack
from dependency import CAST, D, H, I, J, U, Y, gap
from functions import develop
from loops import S, app, arr, lam, loop, pi, w, x, y, z

P = arr(D, S)
L = arr(Y, S)


def wrap(f, v, expose=False):
    # f and v in current context. h, k, d are new.
    receiver = arr(U, arr(U, inst(f[2], v) if expose else app(f, v)))
    m = lam(U, app(z, lift(f, 3), lift(v, 3)))
    return pi(H, pi(arr(lift(receiver), S), app(x, m)))


def op(mode):
    assert mode in ('force', 'delay')
    # Under g:P. Build a new function with lifted g in the lambda body.
    f = y if mode == 'force' else lam(D, arr(S, app(z, x)))
    return lam(D, arr(S, wrap(f, x, mode != 'force')))


@cache
def nf(t):
    """Only for terminating pieces. Never reduce a whole loop here."""
    if len(t) == 2:
        return t
    tag, a, b = t
    u = nf(a)
    if tag == '@' and u[0] == 'lam':
        return nf(ref['beta'](u[2], b))
    return tag, u, nf(b)


def parts(t):
    return t[1][1][1], t[1][1][2], t[1][2], t[2]


@cache
def pieces(n):
    # Build with g itself so the last lambda body is the neutral call.
    return tuple(nf(t) for t in parts(loop(x, n, result=P)))


def fill(h, body):
    return lam(h[1], lam(h[2][1], lam(h[2][2][1], body)))


def shell(n, g):
    c, d, h, sc = pieces(n)
    u = h[2][2][2]
    return app(c, d, fill(h, inst(g, u)), sc)


def run(t, n):
    for _ in range(n):
        u = head_step(t)
        assert u is not None and u == head_step(t, ref['beta'])
        t = u
    return t


def check_shells():
    tables = (gap(False), gap(True))
    q = Batch(4, tables, cap=6, queries=25000)
    bad = app(S, S)
    erase = app(lam(P, S), x)
    divergent = app(lam(S, app(x, x)), lam(S, app(x, x)))
    discard = app(lam(S, y), bad)
    assert nf(P) == L and develop(discard) == x
    assert not q.infer((L,), discard).some()
    assert q.ep((L,), x, L).yes == 3
    assert run(inst(erase, shell(0, op('force'))), 1) == S
    # Keep a divergent subterm. The handler need not normalize.
    terms = (x, erase, discard, op('force'), op('delay'), arr(divergent, x))
    for n in range(5):
        c, d, h, sc = pieces(n)
        omega = c[2][2][1][2]
        const = fill(pieces(n+1)[2], w)
        b = nf(inst(h[2][1], omega))
        e = nf(inst(inst(h[2][2][1], const), omega))
        for a, ty in ((omega, h[1]), (const, b), (sc, e)):
            assert q.ep((L,), a, ty) == Decision(3, 0, 0)
        for g in terms:
            check_term(g, 1, 4)
            t = shell(n, g)
            check_term(t, 0, 4)
            # Three handler steps. Only the inserted calls reduce to g.
            t0 = run(app(parts(t)[2], omega, const, sc), 3)
            plug = run(app(h, omega, const, sc), 3)
            assert t0 == ref['beta'](g, plug)
            assert run(plug, 5) == x and inst(g, x) == g
            # One development and the next outer redex.
            dg = develop(g)
            f, o, p, k = parts(run(develop(t), 1))
            assert (f, o, k) == (parts(shell(n, dg))[2], omega, sc)
            # H is lifted under the plus binder, and closed.
            assert p[0] == 'lam' and p[2][0] == '@' and p[2][1] == f
            nxt = parts(shell(n+1, dg))[2]
            shifted = head_step(p[2], ref['beta'])
            assert shifted[2][2] == nxt[2][2][2]
            assert nf(fill(lam(p[1], shifted), x)) == fill(nxt, x)
            inner = run(app(h, o, nxt, k), 3)
            assert run(app(f, o, nxt, k), 3) == ref['beta'](dg, inner)
            assert parts(inner)[:3] == (sc, d, nxt)
            assert nf(inner[2]) == pieces(n+1)[3]
            assert inst(dg, app(sc, d, nxt, nf(inner[2]))) == ref['beta'](
                dg, shell(n+1, dg))
    print('Checked 30 development and dummy-handler paths, plus erasure controls')


def controls():
    tables = (gap(False), gap(True))
    q = Batch(4, tables, cap=6, queries=25000)
    eta = lam(J, app(y, x))
    v = loop(eta, result=Y)
    assert q.ep((), v, Y) == Decision(3, 0, 0)
    for n in range(5):
        r = loop(eta, n, result=Y)
        assert run(app(r, x), 7+2*n) == app(loop(eta, n+1, result=Y), x)
    for mode in ('force', 'delay'):
        g = op(mode)
        assert nf(g) == develop(g)
        win = 2 if mode == 'force' else 3
        expected = Decision(win, 3-win, 0)
        f = x
        for n in range(1, 6):
            q.clear()
            f = nf(inst(g, f))
            a = nf(app(f, I))
            assert a == nf(app(f, CAST))
            assert support(a) == 1 and not list(steps(a))
            for term, target in ((a, S), (f, L)):
                assert q.ep((L,), term, target) == expected
                for j, code in enumerate(tables):
                    assert Literal(4, code).ep((L,), term, target) == bool(win >> j & 1)
            raw = loop(g, n-1, result=P)
            t = shell(n-1, develop(g))
            assert app(*(nf(u) for u in parts(raw))) == t
            assert q.ep((), t, L) == expected
            m = run(app(raw, v), 7+2*(n-1))
            assert m == inst(inst(g, loop(g, n, result=P))[2], v)
            assert q.ep((), m, S) == expected
    print('Checked 40 finite comparisons, 10 shells and 10 products with a looping input')


def signature(values, mode):
    # Direct sort calculation, with no terms, beta evaluator or typing cache.
    def prod(a, b):
        return {values[tuple(sorted((i, j)))] for i in a for j in b
                if {i, j} != {2, 3}}

    zero, e, one = {0}, {0, 1}, {3}
    j = prod(e, prod(prod(zero, e), prod(zero, zero)))
    a = prod(j, j)
    h = prod(prod(a, e), prod(a, prod(one, zero)))
    z = zero if mode == 'force' else prod(e, zero)
    t = prod(one, prod(one, z))
    return 0 in prod(e, prod(h, prod(prod(t, e), zero)))


def sweep():
    pairs = [(a, b) for a in range(4) for b in range(a, 4)
             if (a, b) not in {(0, 0), (2, 3)}]
    stats = Counter()
    for prefix in product(range(4), repeat=3):
        codes, predicted = [], Counter()
        for suffix in product(range(4), repeat=5):
            f = {(0, 0), (0, 1), (1, 3), (0, 0, 0)}
            for (a, b), v in zip(pairs, prefix+suffix):
                f.update(((a, b, v), (b, a, v)))
            values = {(0, 0): 0, **dict(zip(pairs, prefix+suffix))}
            for mode in ('force', 'delay'):
                if signature(values, mode):
                    predicted[mode] |= 1 << len(codes)
            codes.append(pack(4, f))
        q = Batch(4, codes, cap=6, queries=25000)
        for mode in ('force', 'delay'):
            g = op(mode)
            t = loop(g, result=P)
            original = q.ep((P,), g, P)
            assert not original.unknown and original.yes == predicted[mode]
            assert q.ep((L,), nf(g), L) == original
            assert q.ep((), t, P) == original
            for v in (CAST, I):
                assert q.ep((), app(t, v), S) == original
                assert q.ep((), run(app(t, v), 7), S) == original
            stats[mode] += original.yes.bit_count()
    assert stats == {'force': 36682, 'delay': 41294}
    print('65536 tables. All seven queries per mode match the sort calculation.', dict(stats))


if __name__ == '__main__':
    check_shells()
    controls()
    sweep()
