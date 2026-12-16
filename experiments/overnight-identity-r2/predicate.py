"""§55. Testing a predicate as an operator and as a single argument."""
import json

from arguments import context, identity, normal
from boundary import steps
from check import S as e, ap, ar, head, lam, pi, raw
from marked import count
from returns import H, I, bind, redexes, under
from selector import cone, tree


P = pi("T", e, ar("T", e))
G = ar(H, e)


def pack(t, z):
    return pi("k", ar(ar(e, t), e), ap("k", lam("d", e, z)))


def at(t):
    return lam("z", t, pack(t, "z"))


F = lam("T", e, at("T"))
d1 = lam("s", e, ar(e, "s"))
d2 = lam("s", e, ar(ar(e, "s"), e))
g = lam("p", H, ap("p", e, e))
M = ap(g, I)
ve = ap("v", e)
atom = ap("h", g, I, "v", d1, e)
m = lam("d", e, atom)
b = ap("h", g, I, "v", d2, m)


def decl(j):
    t = ap("j", "w")
    a = ap("z", e)
    arg = (ap("p", t, a), ap(F, t, a), ap(at(t), a), pack(t, a))[j]
    return bind(pi, [("j", G), ("w", H), ("z", ar(e, t)), ("r", ar(e, e))],
                ap("r", arg))


D = lam("p", P, pi("h", decl(0), b))


def test_open(n):
    # W exposes e→n, with M reducing to n. Here n still has a sorted future.
    w = ap(lam("s", e, ar(e, n)), e)
    ds = [("v", w)]
    ctx, ns = context(ds)
    check = under(ds, tree)
    check(D, ar(P, e))
    check(ve, n)
    assert raw(n) in cone(raw(M)) and raw(M) not in cone(raw(n))
    assert not redexes(raw(D, ns))
    assert count(raw(D, ns)[2], 0) == 1
    states = [raw(ap(D, F), ns)] + [raw(pi("h", decl(j), b), ns) for j in range(1, 4)]
    assert cone(states[0]) == set(states)
    for pos, t in enumerate(states):
        assert tree(ctx, t)[0] == e
        assert redexes(t) == int(pos < 3)
        if pos < 3:
            assert steps(t) == {states[pos+1]}
    results = ap("p", M, ve), ap(F, M, ve), ap(at(M), ve), pack(M, ve)
    for j, ret in enumerate(results):
        local = ds + ([("p", P)] if j == 0 else []) + [("h", decl(j))]
        here = under(local, tree)
        here(b, e)
        here(atom, ret)
        here(m, ar(e, ret))
        c, names = context(local)
        assert head(tree(c, raw(ap("h", g, I, "v", d1), names))[0]) == raw(ar(e, ret), names)
    c, names = context(ds)
    endpoints = cone(raw(results[-1], names))
    assert all(tree(c, t)[0] == e for t in endpoints)
    return dict(single_steps=3, states=len(states), return_states=len(endpoints),
                domain_delay=redexes(raw(n)))


def test_use():
    # v has assignment e below A, but cannot take unreduced A.
    t = ap(identity(e), e)
    ds = [("v", e)]
    ctx, ns = context(ds)
    for a in (P, H, G):
        under([], tree)(a, e)
    under([], tree)(F, P)
    assert redexes(raw(F)) == 0
    under(ds, tree)(ap(F, t, "v"), e)
    assert raw(t) not in cone(tree(ctx, raw("v", ns))[0])
    start = raw(ap(F, t, "v"), ns)
    final = raw(pack(e, "v"), ns)
    states = cone(start)
    assert {a for a in states if not steps(a)} == {final}
    assert all(tree(ctx, a)[0] == e for a in states)
    assert normal(start) == final
    return dict(states=len(states), exact=False)


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(dict(use=test_use(), open=[test_open(e), test_open(ap(identity(e), e))]),
                     sort_keys=True))
