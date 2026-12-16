"""§§68–70. Finite R proofs and raw erasure controls for the hidden product."""
from functools import cache
import json

from arguments import context, normal
from check import S as e, ap, ar, head, lam, pi, raw, replace
from closecontext import S
from predicate import d1, d2, pack
from projection import TOP, assignments, env, sorts
from returns import H, I, develop, weak_step
from selector import cone, tree


def saturated(t, k):
    return (isinstance(t, tuple) and t[0] == "app" and
            isinstance(t[1], tuple) and t[1][:2] == ("app", k))


@cache
def erase(t, k=0):
    """Contract all literal p T u, p T for p:H. Do not chase new heads."""
    if isinstance(t, int):
        return raw(I) if t == k else t - (t > k)
    if isinstance(t, str):
        return t
    tag, a, b = t
    if saturated(t, k):
        return erase(b, k)
    if tag == "app" and a == k:
        return "lam", erase(b, k), 0
    return tag, erase(a, k), erase(b, k + (tag != "app"))


def outside(t, lo, hi):
    if isinstance(t, int):
        return not lo <= t < hi
    if isinstance(t, str):
        return True
    tag, a, b = t
    n = int(tag != "app")
    return outside(a, lo, hi) and outside(b, lo+n, hi+n)


def checks(t, k=0):
    if not isinstance(t, tuple):
        return []
    tag, a, b = t
    if saturated(t, k):
        x = normal(a[2])
        u = normal(b)
        # Only normalizing controls. A normal product fails the shape check.
        nonprod = not isinstance(x, tuple) or x[0] != "pi"
        local = not outside(u, 0, k)
        if not local:
            assert outside(x, 0, k)
        return [(nonprod, outside(x, 0, k+1), not local)] + checks(b, k)
    return checks(a, k) + checks(b, k + (tag != "app"))


def usage(r):
    a = ap("h", e, d1, e)
    b = ap("h", e, d2, lam("d", e, a))
    ty = pi("z", e, pi("r", ar(e, e), ap("r", r)))
    return pi("h", ty, b)


def erased(a, output):
    return ap(lam("j", e, output), a)


def test(ds, term, kind):
    g, names = context(ds)
    old, ns = context(ds + [("p", H)])
    assert ns == ("p",) + names
    generic = raw(term, ns)
    full = replace(generic, 0, raw(I))
    out = erase(generic)
    assert out in cone(full)
    tests = checks(generic)
    assert tests == kind, tests
    for m in cone(generic):
        assert head(tree(old, m)[0]) == e
        assert all(a and (b or c) for a, b, c in checks(m))
        assert erase(develop(m)) in cone(develop(erase(m)))
        for n in cone(m):
            assert erase(n) in cone(erase(m))
    for t in cone(full):
        assert head(tree(g, t)[0]) == e
    return len(cone(generic)), len(cone(full)), len(cone(out))


def hidden():
    x = erased("z", e)
    v = ap("p", x, "z")
    term = usage(v)
    ans = test([], term, [(True, True, False)])
    # First returns at h e l1 before and after. The index and the supplied
    # argument e differ, but the call is read only in the stored assignment.
    for r, result in ((v, ap("p", erased(e, e), e)), ("z", e)):
        ds = [("p", H), ("h", usage(r)[2])]
        ctx, ns = context(ds)
        call = raw(ap("h", e, d1), ns)
        t = tree(ctx, call)[0]
        assert weak_step(t) == raw(ar(e, result), ns)
        assert tree(ctx, ap(call, e))[0] == raw(result, ns)
    return ans


def moving():
    r = ap("p", e, e)
    x = erased("z", r)
    u = erased("z", ap("v", r))
    t = pi("z", e, pack(r, ap("p", x, u)))
    ds = [("v", S)]
    return test(ds, t, [(True, True, True), (True, False, True), (True, True, True)])


def delayed_product():
    # The generic return cannot reach a product. Its instance can.
    r = ap("p", e, ar(e, e))
    ds = [("v", S)]
    t = pack(r, ap("p", r, ap("v", r)))
    assert normal(raw(r, ("p",)))[0] == "app"
    assert erase(raw(r, ("p",))) == raw(ar(e, e))
    return test(ds, t, [(True, True, True), (True, False, True), (True, True, True)])


def separate():
    # The value uses a local. The earlier q still gives a p-free index.
    w = ap("q", e)
    ds = [("q", ar(e, e))]
    c = pi("z", w, pack(w, ap("p", w, "z")))
    first = test(ds, c, [(True, True, False)])
    generic = raw(pi("X", e, pi("z", "X", pack("X", ap("p", "X", "z")))), ("p",))
    assert checks(generic) == [(True, False, False)]
    assert tree(context([("p", H)])[0], generic)[0] == e
    assert tree((), erase(generic))[0] == e
    return first


def copies():
    def twice(t):
        return pi("k", ar(e, ar(e, e)), ap("k", t, t))

    t = ap(lam("f", ar(e, e), twice(ap("f", e))), ap("p", e))
    u = ap(lam("y", e, twice("y")), ap("p", e, e))
    assert len(checks(develop(raw(t, ("p",))))) == 2
    assert len(checks(develop(raw(u, ("p",))))) == 2
    return test([], t, []), test([], u, [(True, True, True)])


def negative():
    # Do not use the development inequality when there is a third argument.
    g = lam("q", H, e)
    t = raw(ap("p", ar(H, e), g, "p"), ("p",))
    assert checks(t) == [(False, True, True)]
    assert tree(context([("p", H)])[0], t)[0] == e
    assert erase(develop(t)) == raw(ap(g, I))
    assert develop(erase(t)) == e
    assert erase(develop(t)) not in cone(develop(erase(t)))
    return True


def multiple():
    # The table from §52 is deliberately non-functional and e is not isolated.
    a = raw(ar(e, e))
    left = lam("d", e, ap("p", e, "d"))
    old, ns = env([("p", H)])
    m = raw(left, ns)
    for ctx, term in [(old, m), ((), erase(m))]:
        assert a in assignments(ctx, term)
        assert sorts(ctx, a) == {e, TOP}
    return True


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(dict(hidden=hidden(), moving=moving(), delayed=delayed_product(),
                          separate=separate(), copies=copies(),
                          negative=negative(), multiple=multiple()),
                     sort_keys=True))
