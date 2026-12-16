"""A tester with one call and two arguments in §§74–76. Positive R trees."""
import json

from arguments import context, identity, normal
from boundary import steps
from check import S as e, P as s, ap, ar, lam, lift, pi, raw
from localpair import Y as index, zeta
from marked import count
from predicate import F as P, G, H, M, P as K, d1, d2, g, pack
from returns import I, bind, make_checker, redexes, under, weak_step
from selector import cone, tree


pair = [("T", e), ("y", "T")]
Y = bind(pi, pair, pack("T", "y"))
first = ap("D", "T", "y")
second = ap("k0", "T", "y")
L = bind(pi, pair, first)
other = bind(pi, pair, ap(P, "T", "y"))
prefix = [("D", K), ("k0", L), ("r0", ar(L, e))]
V = bind(pi, prefix, e)
a = identity(V)


def wrapper(z):
    return bind(lam, prefix, ap("r0", bind(lam, pair, z)))


def declaration(z):
    t = ap("j", "w")
    args = zeta + [("u", t), *prefix[:2], ("r", ar(e, e)), ("c", ar(V, V))]
    stored = pack(ap("D", t, "u"), ap("b", t, "u"))
    cont = lam("b", L, ap("r", stored))
    return bind(pi, args, ap("c", wrapper(z), "D", "k0", cont))


def stages(t, y):
    return [ap("p", t, y), ap(I, t, y), ap(identity(t), y), y]


def call(u, r):
    return ap("h", g, I, u, P, "v0", r, a)


def body(z, u):
    m = lam("d0", e, ap(call(u, d1), e))
    return pi("v0", Y, pi("h", declaration(z), ap(call(u, d2), m)))


def tester(ds, u, close=False):
    bb = stages(first, second)
    base = [] if close else ds
    ctx, ns = context(base)

    def expr(z):
        b = body(z, u)
        return bind(pi, ds, b) if close else b

    op = lam("p", H, expr(bb[0]))
    under(base, tree)(op, G)
    assert count(raw(op, ns)[2], 0) == 1
    start = raw(ap(op, I), ns)
    end = raw(expr(bb[-1]), ns)
    states = cone(start)
    assert end in states
    assert len(states) == 4*len(cone(raw(u, context(ds)[1])))**2
    for t in states:
        assert tree(ctx, t)[0] == e
    if not redexes(raw(u, context(ds)[1])):
        assert not redexes(raw(op, ns))
        trail = [start] + [raw(expr(z), ns) for z in bb[1:]]
        assert all(steps(x) == {y} for x, y in zip(trail, trail[1:]))
        assert not steps(end)
    return len(states)


def first_products():
    ds = [("v", ar(e, e))]
    u = ap("v", e)
    packed = ap(P, "T", "y")
    val = ap("v0", "T", "y")
    ts = stages(packed, val)
    pre = []
    for j, z in enumerate(stages(first, second)):
        local = ds + ([("p", H)] if j == 0 else [])
        local += [("v0", Y), ("h", declaration(z))]
        ctx, ns = context(local)
        # In the first three rows keep the expanded type. The last
        # unwrapped return has a strictly smaller, literal product.
        w = bind(lam, pair, ts[j])
        under(local, tree)(w, Y if j == 3 else other)
        got = pack(ap(P, M, u), ap(w, M, u))
        for r, result in [(d1, ar(e, got)), (d2, ar(ar(e, got), e))]:
            t = tree(ctx, raw(call(u, r), ns))[0]
            n = 0
            while t[0] != "pi":
                t = weak_step(t)
                n += 1
                assert t and n <= 9
            assert t == raw(result, ns)
            pre.append(n)
        under(local, tree)(ap(call(u, d1), e), got)
        under(local, tree)(got, e)
    assert normal(raw(other)) == raw(Y) != raw(other)
    assert not steps(raw(Y))
    assert set(pre) == {6}
    return pre


def alternative():
    # The lower argument of §73 returns a neutral. A non-functional
    # table allows two sorts for the recovered assignment of its input.
    ctype = pi("X", e, ar(ar(e, "X"), "X"))
    v = lam("X", e, lam("z", "X", ap("c0", "X", lam("d0", e, "z"))))
    ds = [("c0", ctype), ("v", index)]
    u = ap("v", g, I)
    op = lam("p", H, body(ap("p", first, second), u))
    ctx, ns = context(ds)
    under(ds, tree)(v, H)
    goal = body(ap("c0", first, lam("d0", e, second)), u)
    states = cone(raw(ap(op, v), ns))
    assert raw(goal, ns) in states and not redexes(raw(goal, ns))
    assert all(tree(ctx, t)[0] == e for t in states)
    ext = ds + [("v0", Y), *pair]
    gg, names = context(ext)
    full = ap(P, "T", "y")
    val = ap("v0", "T", "y")
    got = pack("T", "y")
    expected, actual = raw(full, names), raw(got, names)
    assert tree(gg, raw(val, names))[0] == actual
    assert actual in cone(expected) and expected not in cone(actual)
    # Both the literal and retained responses pass the same checker.
    off = ap("c0", full, lam("d0", e, val))
    assert tree(gg, raw(off, names))[0] == expected
    for right in [None, lift(actual)]:
        # Choose the alternate output under d0 only. The predicate P
        # in the index still needs the original e at its own product.
        ch = make_checker(False, right)
        assert ch((e, *map(lift, gg)), lift(actual))[0] == (s if right else e)
        assert ch(gg, raw(off, names))[0] == expected
    return len(states)


if __name__ == "__main__":
    assert __debug__
    wd = ap(lam("t0", e, ar(e, "t0")), e)
    print(json.dumps(dict(
        open=tester([("v", wd)], ap("v", e)),
        normal=tester([("v", index)], ap("v", g, I), True),
        closed=tester([], M), first=first_products(),
        other=alternative()), sort_keys=True))
