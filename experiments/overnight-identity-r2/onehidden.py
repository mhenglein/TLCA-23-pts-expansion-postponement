"""One common call, with and without a further argument in its type."""
import json

from arguments import context, identity, normal
from boundary import steps
from check import S as e, ap, ar, lam, pi, raw
from hiddenpair import K, L, P, Y, stages
from marked import count
from predicate import G, H, M, d1, d2, g, pack
from returns import I, bind, redexes, under, weak_step
from selector import cone, tree


V = pi("X", e, pi("x", "X", ar(ar("X", e), e)))
a = identity(V)
local = stages("X", "x")
tag = ("tag", ar(e, e))


def mark(m):
    return ap("tag", m)


base = [("j", G), ("w", H), ("z", mark(ap("j", "w")))]
ctype = pi("X", e, ar(ar(e, "X"), "X"))
probe = lam("X", e, lam("x", "X", ap("C", "X", lam("d0", e, "x"))))


def suffix(t, f):
    return pi("y", t, ap(f, t, "y"))


def declaration(body, extra):
    t = base[-1][1]
    args = base + [("D", K), ("k0", L), ("r", ar(e, e)), ("c", ar(V, V))]
    callback = lam("X", e, lam("x", "X", lam("l", ar("X", e), ap("l", body))))
    if extra:
        typ = suffix(t, "D")
        actual = ap("k0", t)
        out = pack(ap("D", t, "z"), ap("b", "z"))
    else:
        typ, actual, out = t, "z", pack(t, "b")
    cont = lam("b", typ, ap("r", out))
    return bind(pi, args, ap("c", callback, typ, actual, cont))


def call(u, r, op):
    return ap("h", op, I, u, P, "v0", r, a)


def term(body, extra, u, op):
    m = lam("d0", e, ap(call(u, d1, op), e))
    return pi("v0", Y, pi("h", declaration(body, extra), ap(call(u, d2, op), m)))


def fixtures():
    # All these examples still sort at the end.
    delay = ap(identity(e), e)
    w = ap(lam("t0", e, ar(e, mark(delay))), e)
    yield "open", [tag, ("v", w)], ap("v", e), False, g
    y = pi("j", G, pi("w", H, mark(ap("j", "w"))))
    yield "normal", [tag, ("v", y)], ap("v", g, I), True, g
    y = pi("z", e, mark(pack(e, "z")))
    # Use an independent outer g in the third test, so the parameter
    # reduces to the packet with a delayed argument.
    yield "nested", [tag, ("v", y)], ap("v", M), True, lam("p", H, pack(e, ap("p", G, g, "p")))


def run(ds, u, close, op, extra):
    outer = [] if close else ds
    c, ns = context(outer)

    def inst(b):
        ans = term(b, extra, u, op)
        return bind(pi, ds, ans) if close else ans

    pred = lam("p", H, inst(local[0]))
    under(outer, tree)(pred, G)
    assert count(raw(pred, ns)[2], 0) == 1
    states = cone(raw(ap(pred, I), ns))
    u_states = cone(raw(u, context(ds)[1]))
    assert len(states) == 4*len(u_states)**2
    assert all(tree(c, t)[0] == e for t in states)
    if len(u_states) == 1:
        assert not redexes(raw(pred, ns))
        route = [raw(ap(pred, I), ns)] + [raw(inst(b), ns) for b in local[1:]]
        assert all(steps(t) == {n} for t, n in zip(route, route[1:]))
        assert not steps(route[-1])
    # The same written mark is effective only at the direct input
    # in the conditional negative construction. Here both replies work.
    fresh = [("C", ctype), *outer]
    ext, names = context(fresh)
    marked = ap("C", "X", lam("d0", e, "x"))
    tested = cone(raw(ap(pred, probe), names))
    assert len(tested) == len(states)
    assert raw(inst(marked), names) in tested
    assert all(tree(ext, t)[0] == e for t in tested)

    def first(b, applied, more):
        local_ds = [*more, *ds, ("v0", Y), ("h", declaration(b, extra))]
        cc, nn = context(local_ds)
        t = mark(ap(op, I))
        term0 = pack(ap(P, t, u), ap(applied, u)) if extra else pack(t, applied)
        under(local_ds, tree)(term0, e)
        for r, result in [(d1, ar(e, term0)), (d2, ar(ar(e, term0), e))]:
            x = tree(cc, raw(call(u, r, op), nn))[0]
            for _ in range(6):
                assert x[0] == "app"
                x = weak_step(x)
            assert x == raw(result, nn)

    t = mark(ap(op, I))
    x, y = (suffix(t, P), ap("v0", t)) if extra else (t, u)
    for i, (b, applied) in enumerate(zip(local, stages(x, y), strict=True)):
        first(b, applied, [] if i else [("p", H)])
    first(marked, ap("C", x, lam("d0", e, y)), [("C", ctype)])
    return [len(states), len(tested)]


def exact():
    # Compare the two assignments of the argument before applying it.
    t = mark(M)
    ds = [tag, ("v0", Y), ("C", ctype)]
    c, ns = context(ds)
    x = suffix(t, P)
    value = ap("v0", t)
    expected = pi("y", t, pack(t, "y"))
    got = tree(c, raw(value, ns))[0]
    assert got == raw(expected, ns) and got != raw(x, ns)
    assert normal(raw(x, ns)) == normal(got)
    # The t copies can reduce independently but a product cannot
    # become P applied to t,y. This is a directional check.
    assert all(p[2][0] == "pi" for p in cone(got))
    assert raw(x, ns) not in cone(got)
    res = ap("C", x, lam("d0", e, value))
    assert tree(c, raw(res, ns))[0] == raw(x, ns)
    assert tree(c, raw(x, ns))[0] == tree(c, got)[0] == e
    return len(cone(got))


def tags():
    # Independently change a copied index and a copied argument.
    # The source and target strips correspond to X,x and tag,v.
    t0 = ap(lam("t", e, e), e)
    a0 = ap(identity(e), e)
    ds = [tag, ("v", pi("z", e, mark(e)))]
    u = ap("v", a0)
    c, ns = context(ds)

    def decode(t, d=0):
        if t == e:
            return e
        if isinstance(t, int):
            assert t < d
            return t
        typ, op, arg = t
        if typ == "app" and op in (d, d+1):
            assert arg in cone(raw(a0 if op == d else t0))
            return op
        return typ, decode(op, d), decode(arg, d+int(typ != "app"))

    src = raw(pack("X", ap(identity("X"), "x")), ("x", "X"))
    actual = raw(pack(mark(t0), ap(identity(mark(t0)), u)), ns)
    states = cone(actual)
    assert all(tree(c, t)[0] == e for t in states)
    assert {decode(t) for t in states} == cone(src)
    return len(states)


if __name__ == "__main__":
    assert __debug__
    pairs = {name: [run(*args, extra) for extra in (False, True)]
             for name, *args in fixtures()}
    print(json.dumps(dict(inputs=pairs, assignments=exact(), tags=tags()),
                     sort_keys=True))
