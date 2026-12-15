"""Exact projections and the single local pair in §§71–72."""
import json

from arguments import context, identity, normal
from boundary import steps
from check import S as e, ap, ar, lam, pi, raw, replace
from closecontext import S
from predicate import G, H, M, d1, d2, g, pack
from returns import I, bind, redexes, under, weak_step
from scope import erase
from selector import cone, tree


def exact():
    # Combine a normal product with a family read at a bound type.
    v = [("v", S)]
    X = "X"
    inside = ap("p", X, ap("v", X))
    E = ar(e, e)
    T = ar(E, E)
    other = ap("p", T, lam("f", E, "f"))
    # Both calls can be fully erased under an index binder. The second
    # returns a product-typed value which is used as an argument.
    m = pi(X, e, pi("z", ar(T, ar(X, e)), ap("z", other, inside)))
    ctx, ns = context(v+[("p", H)])
    t = raw(m, ns)
    ans = erase(t)
    dest, names = context(v)
    assert tree(ctx, t)[0] == tree(dest, ans)[0] == e
    assert ans == raw(pi(X, e, pi("z", ar(T, ar(X, e)),
                                 ap("z", lam("f", E, "f"), ap("v", X)))), names)
    assert not redexes(t) and not redexes(ans)
    # A local index made nonnormal by the actual supply. The two copies
    # of the argument may have reduced in either order before recovery.
    old = ap("p", M, ap("v", M))
    yes = raw(ap("v", M), names)
    all_old = cone(raw(old, ns))
    for t0 in all_old:
        _, (_, p, x), actual = t0
        assert p == 0
        assert tree(ctx, t0)[0] == x
        projected = ap(0, x)
        assert projected in cone(yes)
        assert tree(dest, projected)[0] == x
        assert normal(replace(actual, 0, raw(I))) == normal(projected)
    # Simulating the actual's independent reductions is too strong.
    assert yes not in cone(raw(ap("v", e), names))
    return len(all_old)


zeta = [("j", G), ("w", H)]
B = ap("j", "w")
Y = bind(pi, zeta, B)
V = pi("X", e, ar("X", ar(ar(e, e), e)))
J = identity(V)


def template(v):
    return lam("X", e, lam("y", "X", lam("r", ar(e, e),
               ap("r", pack("X", v)))))


def declaration(v):
    return bind(pi, zeta+[("z", B), ("r", ar(e, e)), ("k", ar(V, V))],
                ap("k", template(v), B, "z", "r"))


def tester(ds, u, close=False):
    variable = ap("p", "X", "y")

    def f(v):
        return ap("h", g, I, u, v, J)

    atom = ap(f(d1), e)
    b = ap(f(d2), lam("d", e, atom))

    def inp(v):
        m = pi("h", declaration(v), b)
        return bind(pi, ds, m) if close else m

    base = [] if close else ds
    t = lam("p", H, inp(variable))
    c, ns = context(base)
    val = under(base, tree)
    val(t, G)
    val(J, ar(V, V))
    orig = raw(ap(t, I), ns)
    first = raw(inp(ap(I, "X", "y")), ns)
    prev = raw(inp(ap(identity("X"), "y")), ns)
    last = raw(inp("y"), ns)
    if close:
        assert not redexes(raw(t))
        assert steps(orig) == {first} and steps(first) == {prev}
        assert steps(prev) == {last} and not steps(last)
    assert last == erase(raw(inp(variable), ("p",)+ns))
    states = cone(orig)
    assert {first, prev, last} <= states
    assert all(tree(c, v)[0] == e for v in states)
    traces = []
    for end, answer in [(variable, ap("p", M, u)), ("y", u)]:
        extra, ns = context(ds+[("p", H), ("h", declaration(end))])
        ftype = tree(extra, raw(f(d1), ns))[0]
        path = [ftype]
        while path[-1][0] != "pi":
            assert len(path) < 12
            path.append(weak_step(path[-1]))
        assert path[-1] == raw(ar(e, pack(M, answer)), ns)
        assert tree(extra, raw(atom, ns))[0] == raw(pack(M, answer), ns)
        assert len(path) == 6
        traces.append(len(path)-1)
    return len(states), len(cone(last)), traces


def probe():
    # A fresh neutral operator checks the very lambda used by the identity test.
    D = pi("X", e, ar(ar(e, "X"), "X"))
    base = [("v", Y), ("c", D)]
    v = ap("v", g, I)
    c, ns = context(base)
    X, y = "X", "y"
    f = lam(X, e, lam(y, X, ap("c", X, lam("d", e, y))))
    under(base, tree)(f, H)

    def call(r):
        return ap("h", g, I, v, r, J)

    b = ap(call(d2), lam("d", e, ap(call(d1), e)))
    t = lam("p", H, pi("h", declaration(ap("p", X, y)), b))
    a = raw(ap(t, f), ns)
    z = ap("c", X, lam("d", e, y))
    endpoint = raw(pi("h", declaration(z), b), ns)
    assert not redexes(endpoint)
    assert endpoint in cone(a) and len(cone(a)) == 4
    assert all(tree(c, w)[0] == e for w in cone(a))
    under(base+[("h", declaration(z))], tree)(
        ap(call(d1), e), pack(M, ap("c", M, lam("d", e, v))))
    # Actual response under a changed name of the stored type. The
    # incompatible expansion is not required to type the dummy binder.
    witness = lam("d", e, e)
    under([], tree)(witness, ar(e, e))
    assert raw(ar(e, e)) in cone(raw(ar(e, M)))
    assert raw(ar(e, M)) not in cone(raw(ar(e, e)))
    return len(cone(a))


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(dict(index=exact(), probe=probe(),
                          normal=tester([("v", Y)], ap("v", g, I), True),
                          open=tester([("v", ap(lam("d", e, ar(e, e)), e))], ap("v", e)),
                          closed=tester([], M)), sort_keys=True))
