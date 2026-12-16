"""§§65–66. A polymorphic closed neutral and a non-injective closing map."""
import json

from arguments import identity, normal
from check import S as e, P as p, ap, ar, check, graph, lam, pi, raw, replace
from closedhead import head_paths, make
from projection import TOP, assignments, env, sorts, verify
from returns import develop, weak_step
from selector import cone


S = pi("L", e, "L")
O = make(S)


def realizer(ty):
    # Check in o:S and use exact substitution of O. No normalization of O.
    return ap("o", ar(e, ty), e)


def erased(u):
    return ap(lam("x0", e, e), u)


def overlap():
    ds = [("x", e), ("y", e), ("w", erased("x"))]
    g, ns = env(ds)
    a, b = (raw(erased(t), ns) for t in ("x", "y"))
    assert a != b and normal(a) == normal(b) == e
    assert assignments(g, raw("w", ns)) == {a}
    assert cone(a) == {a, e} and b not in cone(a)
    assert e in sorts(g, b)
    # The closing images of x and y coincide, including their annotations.
    xo = yo = realizer(e)
    wo = realizer(erased(xo))
    verify([("o", S)], wo, erased(yo))
    assert raw(erased(xo), ("o",)) == raw(erased(yo), ("o",))
    # Lifting a colliding pair through a binder keeps a hidden argument.
    test = lam("d0", e, "w")
    verify(ds, test, ar(e, erased("x")))
    verify([("o", S)], lam("d0", e, wo), ar(e, erased(yo)))
    # A second typing of the same term can differ at a terminal sort.
    # Colliding images do not equate e and TOP in that test.
    for ty in (ar(e, p), ar(p, p)):
        seen = sorts((), raw(ty))
        assert seen == ({e, TOP} if ty == ar(e, p) else {TOP})
        for s in seen:
            assert s in sorts(*in_o(ty))
    ctx, names = env([("o", S)])
    # A simple mixed product has the same two outputs after collision.
    for item, left, right in ((ds, "x", "y"), ([("o", S)], xo, yo)):
        c, ns = env(item)
        for v in (left, right):
            assert sorts(c, raw(ar(v, p), ns)) == {e, TOP}
    obj = realizer(p)
    assert assignments(ctx, raw(obj, names)) == {p}
    return dict(same_images=True, same_written=False, two_outputs=True)


def in_o(t):
    ctx, names = env([("o", S)])
    return ctx, raw(t, names)


def product():
    # First expose the very supplied product despite an expanded variable.
    q = ar(e, erased(e))
    u = raw(q)
    for context in (identity(e), lam("x", e, ap(identity(e), "x"))):
        z = ap(context, "L")
        assert normal(raw(z, ("L",))) == 0
        t = raw(ap(context, q))
        assert {x for x in cone(t) if isinstance(x, tuple) and x[0] == "pi"} == cone(u)
        while t[0] == "app":
            t = weak_step(t)
        assert t == u
    return len(cone(u))


def synchronized():
    # Two copies of one image may reduce independently. Test the joint
    # target by a complete development on a small open input.
    z = realizer(erased(e))
    m = ap(lam("v", e, ar("v", "x")), "x")
    source = raw(m, ("x",))
    image = raw(z, ("o",))
    actual = replace(source, 0, image)
    out = replace(develop(source), 0, develop(image))
    assert develop(actual) == out
    target = raw(ar(realizer(e), realizer(e)), ("o",))
    assert out == target
    endpoints = cone(actual)
    assert all(target in cone(t) for t in endpoints)
    assert all(e in sorts(in_o(e)[0], t) for t in endpoints)
    return len(endpoints)


if __name__ == "__main__":
    assert __debug__
    typ, proof = check(O)
    assert typ == raw(S)
    result = graph(proof)
    assert result["status"] == "PASS" and result["rank"] == 2
    print(json.dumps(dict(paths=head_paths(O), graph=result, overlap=overlap(),
                          product=product(), synchronized=synchronized()), sort_keys=True))
