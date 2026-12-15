"""Try to get an early typing in the data test. See notes/route-a-data.md."""
from collections import Counter
from functools import lru_cache
import json

from audit import Literal, ref
from beta import head_step, lift, steps
from challenge import raw
from checker import Batch, check_term, support
from dependency import CAST, D, I, Y, programs
from feedback import nf, run
from functions import develop
from loops import S as E, app, arr, lam, loop, pi, x, y, z, w
from predicate_loss import cell, check_cell, observation, selectors, under


@lru_cache(20000)
def common(t, u, fuel=4):
    """Find a common reduct by congruence before forcing divergent heads.

    Try at most fuel root steps per syntax path. None is inconclusive.
    Check each root contraction with two substitution algorithms.
    """
    if t == u:
        return t
    if len(t) == 3 and t[0] == u[0]:
        left = common(t[1], u[1], fuel)
        if left is not None:
            right = common(t[2], u[2], fuel)
            if right is not None:
                return t[0], left, right
    if fuel:
        for src, dst in ((t, u), (u, t)):
            if src[0] == '@' and src[1][0] == 'lam':
                meet = common(under(src[1][2], src[2]), dst, fuel-1)
                if meet is not None:
                    return meet
    return None


class WithJoins(Batch):
    def agree(self, t, u):
        return common(t, u) is not None or super().agree(t, u)


C = arr(E, Y)
V = lam(E, I)


def gate(b, a):
    # b has exactly one available name v:D. a can have any context.
    f = lam(arr(C, D), under(b, app(x, V)))
    g = lam(C, app(x, lift(a)))
    t = app(f, g)
    assert under(f[2], g) == under(b, app(g, V))
    assert under(g[2], V) == app(V, a)
    assert under(V[2], a) == I
    return t


def passive(b):
    # CAST is the identity at D applied to I after reducing its input domain.
    old = under(b, CAST)
    t = gate(b, b)
    k = pi(D, t)
    p = arr(arr(E, old), E)
    # Under v:D, k, p and d. v occurs as data exactly once.
    m = pi(k, pi(p, app(x, lam(E, app(z, w)))))
    return t, m, gate(b, m)


N = pi(E, arr(arr(x, x), arr(x, x)))
B, (TRUE, FALSE) = selectors(2)
P = arr(N, arr(N, arr(E, E)))


def numeral(n):
    body = x
    for _ in range(n):
        body = app(y, body)
    return lam(E, lam(arr(x, x), lam(y, body)))


SUCC = lam(N, lam(E, lam(arr(x, x), lam(y, app(y, app(w, z, y, x))))))
ZERO = lam(N, app(x, B, lam(B, FALSE), TRUE))


def predecessor():
    # Under n, X, f, x. G = (X → X) → X. One step maps g to λh.h (g f).
    end = arr(z, z)
    g = arr(end, z)
    inc = lam(g, lam(lift(end), app(x, app(y, w))))
    seed = lam(end, y)
    t = app(w, g, inc, seed, lam(z, x))
    return lam(N, lam(E, lam(arr(x, x), lam(y, t))))


# A finite control for the unknown halting predicate. Input 0 never stops.
# A positive n stops at the first t with pred^t(n) = 0.
PRED = predecessor()
H = lam(N, lam(N, app(app(ZERO, y), B, FALSE, app(ZERO, app(x, N, PRED, y)))))
# Under g:P,n:N,t:N,a:e. Return e or pass the same a to the next stage.
G = lam(N, lam(N, lam(E, app(H, z, y, E, E, app(w, z, app(SUCC, y), x)))))
W = loop(G, result=P)


def declaration(b):
    # Under n:N and v:D, b sees v at index 0.
    old = under(b, CAST)
    target = arr(E, old)
    family = pi(N, pi(D, gate(b, app(W, y, numeral(0), b))))
    both = pi(B, app(x, E, family, arr(target, E)))
    return target, family, both


def subject(n):
    return app(x, FALSE, lam(E, app(y, TRUE, numeral(n), I)))


def finite():
    """Falsify the common-reduct check and try to lose a marked argument."""
    terms = sum((raw(n, 1) for n in (1, 3, 5)), ())
    counts = Counter()
    # All terms are raw, with one available variable. No typing assumption.
    cones = {t: ref['closure'](t) for t in terms}
    for t in terms:
        for u in terms:
            v = common(t, u)
            if v is not None:
                assert v in cones[t] and v in cones[u]
                counts['joins'] += 1
            counts['pairs'] += 1
    # Sort 1 is absent from the templates. This application is untypable.
    marker = app(('s', 1), E)

    @lru_cache(20000)
    def contains(t):
        return t == marker or (len(t) == 3 and (contains(t[1]) or contains(t[2])))

    for b in terms:
        erased = ref['closure'](under(b, I))
        cone = ref['closure'](gate(b, marker))
        counts['gates'] += 1
        for r in cone:
            assert set(steps(r)) == set(ref['steps'](r))
            if not contains(r):
                assert r in erased
                counts['absent'] += 1
            counts['reducts'] += 1
    # A bad argument by itself is insufficient. A constant b erases it.
    lit = Literal(2, 17)
    t = gate(E, marker)
    assert not lit.types((), t)
    assert run(t, 1) == E and lit.ep((), E, E)
    return counts


def clocks(q):
    counts = Counter()
    for u, a in ((H, arr(N, arr(N, B))), (PRED, arr(N, N)), (SUCC, arr(N, N)),
                 (G, P), (W, P)):
        ctx = (P,) if u == G else ()
        assert q.ep(ctx, u, a).yes == q.all
    for i in range(3):
        t = loop(G, index=i, result=P)
        nxt = loop(G, index=i+1, result=P)
        assert run(t, 6+2*i) == under(G, nxt)
        assert q.ep((), check_cell(i, P, G), P).yes == q.all
        counts['cells'] += 1

    # F_k for n = 0. From oldest to newest the context is marker:e,g:P.
    # The open replacements retain g at index 0 and the marker at index 1.
    dg = G
    f = app(x, numeral(0), numeral(0), y)
    for k in range(4):
        supply = cell(k, P, dg)
        assert not support(supply) and supply[0] == '@'
        assert run(supply, 5)[0] == 'lam'  # Only initial visibility matters.
        u = f
        for _ in range(k):
            u = develop(u)
        assert nf(u) == app(x, numeral(0), numeral(k), y)
        assert support(u) == 2 and support(under(u, supply)) == 1
        counts['factor_endpoints'] += 1
        dg = develop(dg)
        if not k:
            # Plain instantiation deletes g and would identify the two names.
            assert support(under(f, dg)) == 1
        f = under(lift(f, 1, 1), dg)

    # On the actual loop, compare weak-head traces. The 600-step prefix
    # alone can say nothing about permanent survival at n = 0.
    for n in range(5):
        t = app(W, numeral(n), numeral(0), x)
        for j in range(600):
            if t == E:
                break
            u = head_step(t)
            assert u is not None and u == head_step(t, ref['beta'])
            if not n:
                assert support(u) == 1
            t = u
            counts[f'head_steps_{n}'] += 1
        assert (t == E) == bool(n)

    # Only normalize finite iterates with a fresh g in place of the tail.
    # Never run nf on W. Under g:P,x:e, the last variable x is the marker.
    cut = x
    for k in range(8):
        for n in range(6):
            a, t = numeral(n), numeral(k)
            assert nf(app(H, a, t)) == (TRUE if 0 < n <= k else FALSE)
            m = app(lift(cut), a, numeral(0), x)
            want = E if 0 < n < k else app(y, a, t, x)
            assert nf(m) == want
            counts['cuts'] += 1
            if k in (1, 2) and n in (0, 1, 2):
                for v in steps(m):
                    assert nf(v) == want
                    counts['alternate_first_steps'] += 1
        cut = under(G, cut)
    return counts


def typed(q):
    counts = Counter()
    # The certificate for K ≡ N→D→old does not evaluate H or unfold W.
    for name, body in programs():
        b = observation(body)
        assert q.ep((D,), b, E).yes == q.all
        assert support(b) <= 1
        old = under(b, CAST)
        t, m, u = passive(b)
        for v in (t, m, u):
            for ctx, term in (((D,), v), ((Y,), v), ((), under(v, I))):
                assert q.ep(ctx, term, E).yes == q.all
                counts['changed_checks'] += 1
        # The sole free occurrence in m is the last operand of k.
        assert m[2][2][2][2] == app(z, w)
        assert not support(m[1]) and not support(m[2][1])
        assert common(u, old) is not None
        target, k, both = declaration(b)
        closed = arr(N, arr(D, old))
        assert common(k, closed) is not None
        for ty in (target, k, both):
            assert not support(ty)
            assert q.ep((), ty, E).yes == q.all
        for n in (0, 1, 2, 3):
            code = numeral(n)
            # Check both exposed products of the single-variable declaration.
            for flag, ty in ((TRUE, k), (FALSE, arr(target, E))):
                assert run(under(both[2], flag), 3) == ty
            assignment = under(under(k[2], code)[2], I)
            assert assignment == gate(b, app(W, code, numeral(0), under(b, I)))
            assert common(assignment, old) is not None
            r = subject(n)
            check_term(r, 1, 2)
            assert not list(steps(r)) and not list(ref['steps'](r))
            assert q.ep((both,), r, E).yes == q.all
            counts['normal_subjects'] += 1
        counts[name] += 1
        q.clear()
        common.cache_clear()
    return counts


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    tables = [i for i in range(4096) if i & 17 == 17]
    batch = WithJoins(2, tables, cap=4, queries=40000)
    print(json.dumps(dict(finite=finite(), clocks=clocks(batch),
                          tables=len(tables), typed=typed(batch)), sort_keys=True))
