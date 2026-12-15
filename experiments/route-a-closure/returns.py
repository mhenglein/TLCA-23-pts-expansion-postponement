"""Pressure tests for dependent calls whose assigned result is a C018 stage."""
from collections import Counter
from itertools import product
import json

from audit import Literal, ref
from beta import lift, steps
from challenge import raw
from checker import Batch
from consumer import ordinary
from loops import S as E, app, arr, lam, loop, pi, x, y
from overlap import advance, inline, key
from transition import BASE, CTX, Q, R, code

J = arr(E, E)
DROP = app(lam(E, E), E)


def guard(b):
    # The newest free variable of b is the recursive result Y:e.
    return pi(J, app(x, lift(b)))


def feed(term, supplies, depth=0):
    if len(term) == 2:
        if term == ('v', depth):
            return lift(next(supplies), depth)
        return term
    k, a, b = term
    return k, feed(a, supplies, depth), feed(b, supplies, depth+(k != '@'))


def project(t, depth=0):
    # The newest free variable c can only occur at the head of a full triple.
    if len(t) == 2:
        assert t != ('v', depth)
        return t
    u = t
    for _ in range(3):
        if u[0] != '@':
            break
        u = u[1]
    else:
        if u == ('v', depth):
            return u
    k, a, b = t
    return k, project(a, depth), project(b, depth+(k != '@'))


def neutral():
    # Compare full finite R assignment sets, including reductions of types.
    # Source Y:e and target c:e→e→e→e come after h:ΠT:e.T.
    src = (E,) + CTX
    dst = (arr(E, arr(E, J)),) + CTX
    first, second = app(x, DROP, E, E), app(x, J, E, E)
    fixed = (first,)*4
    mixed = (first, second)*2
    stats = Counter()
    for n, table in [(1, 3), (2, 17), (2, 49), (2, 2199), (2, 4095),
                     (3, code(BASE))]:
        spec = Literal(n, table)
        for ctx in (src, dst):
            assert all(spec.sorted(ctx[j+1:], ty) for j, ty in enumerate(ctx))
        for size in (1, 3, 5):
            for t in raw(size, 2):
                same = feed(t, iter(fixed))
                if same == t:
                    continue
                uneven = feed(t, iter(mixed))
                old = spec.types(src, t)
                for value in {same, uneven}:
                    assert project(value) == t
                    actual = spec.types(dst, value)
                    assert {project(v) for v in actual} <= old
                    stats['R_inputs'] += 1
                    stats['R_assignments'] += len(actual)
                    for v in steps(value):
                        p = project(v)
                        assert p == t or p in ref['steps'](t)
                        stats['steps'] += 1
                if n == 3:
                    before, after = ordinary(src, t), ordinary(dst, same)
                    assert (before is None) == (after is None)
                    if after:
                        assert project(after) == before
                        stats['D_typed'] += 1
                    stats['D_inputs'] += 1
        spec.types.cache_clear()
    # Decoding does not imply that *different* images can be supplied back.
    pair = pi(arr(x, E), app(x, app(('v', 2), y)))
    assert ordinary(src, pair) == E
    assert ordinary(dst, feed(pair, iter(mixed))) is None
    # Convertible assignment alone does not give the exact R conclusion.
    bad = (arr(E, arr(E, arr(E, DROP))),) + CTX
    assert DROP in spec.types(bad, first) and DROP not in spec.types(src, x)
    return dict(stats)


def templates():
    # Identity, erasure, duplication, an internal expansion, a divergent
    # body and the same divergence in an erased argument.
    divergent = loop(x)
    return [x, E, arr(x, x), app(lam(E, x), x), arr(x, divergent),
            app(lam(E, y), divergent)]


def tags(bodies):
    # Only the selected lambda needs a marker. Use a fresh raw constant.
    alpha = ('s', 3)

    def mark(h, i):
        if i:
            return lam(h[1], app(mark(h[2][1], i-1), h[2][2]))
        a, c = h[2], h[2][2]
        return lam(h[1], lam(a[1], lam(app(alpha, c[1]), c[2])))

    def inspect(t, allowed):
        if len(t) == 2:
            return t, 0
        tag, a, b = t
        a, left = inspect(a, allowed)
        b, right = inspect(b, allowed)
        hit = tag == 'lam' and a[:2] == ('@', alpha)
        if hit:
            a = a[2]
            assert a[0] == a[2][0] == 'pi'
            assert a[2][2][:2] == ('@', y)
            assert project(b) in allowed
        return (tag, a, b), hit + left + right

    stats = Counter()
    for body, i in product(bodies, range(2)):
        f = inline(body, i)[1]
        marked = app(f[1], mark(f[2], i))
        allowed = {body, *ref['steps'](body)}
        for j in range(5+2*i):
            for child, expected in zip(steps(marked), ref['steps'](f), strict=True):
                erased, n = inspect(child, allowed)
                assert n and erased == expected
                stats['steps'] += 1
                stats['copies'] += n
            if j < 4+2*i:
                f, marked = advance(f, 1), advance(marked, 1)
        assert marked[0] == 'lam' and marked[1] == app(alpha, f[1])
    return dict(stats)


def returns(bodies):
    tables = [n for n in range(4096) if n & 17 == 17]
    base = Batch(2, tables, cap=3)
    three = [Batch(3, [code(BASE)], cap=k) for k in (3, 10)]
    stats = Counter()
    for body, i in product(bodies, range(2)):
        # A is the normal form of E(d^i Ω), independent of the operator.
        a = key(inline(arr(E, x), i))[0][1]
        for template in body, guard(body):
            w = inline(template, i)
            step = advance(w, 5+2*i)
            assert step == ref['beta'](template, inline(template, i+1))
            assert base.ep((), w, E).yes == base.all
            assert base.ep((), step, E).yes == base.all
            stats['typed_pairs'] += base.all.bit_count()
        # At this point w is the guarded stage F C and step its first product.
        f, c = w[1:]
        g = pi(arr(a, E), app(x, c))
        m = lam(R, app(y, lift(f, 2)))
        for b in three:
            assert b.ep((), g, E).yes and b.ep((), f, arr(a, E)).yes
            assert b.infer((g,), app(x, lift(f))).types.get(w) == 1
            assert b.ep((), step, Q).yes and b.ep((R, g), m[2], step).yes
            result = b.ep((g,), m, arr(R, step))
            assert not result.no
            if b.cap == 3:
                stats['unknown_at_three'] += result.unknown
            else:
                assert result.yes
                assert b.infer((g,), m).types.get(arr(R, step)) == 1
                stats['found_at_ten'] += result.yes
    return dict(stats)


def obstruction():
    # In Θ, h : ΠT:e.T. This template exposes the *required* path forever.
    # The open Y:e is neutral, so it cannot supply the q needed by r→Y.
    forced = pi(arr(arr(R, x), E), app(x, lam(R, app(('v', 3), ('v', 2)))))
    assert ordinary((E,) + CTX, forced) is None
    b = Batch(3, [code(BASE), code(BASE | {(2, 0, 0)})], cap=5)
    assert b.ep((E,) + CTX, forced, E).yes == 0b10
    for i in range(3):
        t = inline(forced, i)
        u = advance(t, 5+2*i)
        child = inline(forced, i+1)
        assert u == ref['beta'](forced, child)
        # Each additional move starts from the exact child under k,d.
        assert u[2] == app(x, lam(R, app(('v', 2), lift(child, 2))))
        assert b.ep(CTX, t, E).yes == 0b10 and b.ep(CTX, u, Q).yes == 0b10
    return 3


def callable_control():
    # Returning a function defeats ordinary reflection. The true argument
    # selects J before the next copy of the bad branch needs a typing.
    bit = arr(E, J)
    true = lam(E, lam(E, y))
    fn = arr(bit, E)
    b = Batch(3, [code(BASE)], cap=4)
    found = 0
    for j in J, arr(E, loop(x)):
        body = lam(bit, app(x, j, arr(R, app(y, true))))
        assert b.ep((fn,), body, fn).no
        target = lam(bit, app(x, j, arr(R, j)))
        assert b.infer((), target).types.get(fn) == 1
        for i in range(2):
            t = loop(body, i, result=fn)
            child = loop(body, i+1, result=fn)
            u = advance(t, 6+2*i)
            assert u == ref['beta'](body, child)
            assert u == lam(bit, app(x, j, arr(R, app(child, true))))
            assert advance(app(child, true), 11+2*i) == j
            found += 1
    return found


def sharpness():
    # Some reduct is essential. A literal e cannot itself be a function.
    b = Batch(3, [code(BASE)], cap=4)
    for v in (x, arr(E, x)):
        bad = app(lam(E, lift(v)), app(E, E))
        t, u = inline(bad, 0), inline(v, 0)
        assert u in ref['steps'](t)
        assert b.ep((), t, E).no and b.ep((), u, E).yes
    # A constant return carries a recursive argument but needs no recursion
    # in the codomain proof. g:ΠY:e.J, so g Y always has assignment J.
    ctx = (arr(E, J),)
    body = pi(arr(arr(R, J), E), app(x, lam(R, app(('v', 3), ('v', 2)))))
    assert b.ep((E,) + ctx, body, Q).yes
    for i in range(2):
        u = advance(inline(body, i), 5+2*i)
        assert u == ref['beta'](body, inline(body, i+1))
        assert b.ep(ctx, u, Q).yes
    return 4


if __name__ == '__main__':
    bodies = templates()
    print(json.dumps(dict(neutral=neutral(), tags=tags(bodies), returns=returns(bodies),
                          forced=obstruction(), controls=sharpness(),
                          callable_cases=callable_control()), sort_keys=True))
