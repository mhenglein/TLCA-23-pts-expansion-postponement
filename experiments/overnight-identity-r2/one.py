"""§35. A sole redex in the declaration. Small positive R examples only."""
import json

from arguments import down, identity, normal, root
from boundary import steps
from check import S, ap, ar, lam, pi, raw, replace, uses
from marked import count, descendants
from returns import A as actual, D, D0, J, bind, make_checker, predicate, redexes, under


def marked(x, value):
    return ap(lam("v", x, lam("w", S, "v")), value, "u")


DU = ar(J, predicate(marked("X", "x")))
DM = ar(J, predicate(ap(lam("w", S, "x"), "u")))


def run(delayed):
    # Both domains are R sorted. In the second case neither reaches the other.
    a = ar(ap(identity(S), S), S) if delayed else ar(S, S)
    y = ap(lam("q", S, ar("q", S)), S) if delayed else a
    tree = make_checker()
    here = under([("u", S)], tree)
    assert normal(raw(a)) == normal(raw(y))
    if delayed:
        assert not down(raw(a), raw(y)) and not down(raw(y), raw(a))
    for decl in (DU, DM, D0, D):
        here(decl, S)
    first, middle, last = [raw(t, ("u",)) for t in (DU, DM, D0)]
    assert [redexes(t) for t in (first, middle, last)] == [1, 1, 0]
    assert [count(t, 0) for t in (first, middle, last)] == [1, 1, 0]
    assert steps(first) == {middle} and steps(middle) == {last}
    assert not steps(last)
    under([], tree)(actual, D0)

    # C(x) = x e. The written old type has no u, even in its cast.
    f = lam("x", a, ar(S, ap("x", S)))
    ds = [("s", J), ("z", y), ("d", S)]
    m = bind(lam, ds, ap("h", "s", a, f, "z", S))

    def result(term):
        return bind(pi, ds, ap(term, S))

    old = result(ap(identity(a), "z"))
    new = result(marked(a, "z"))
    after = result("z")
    b = pi("k", ar(ar(S, old), S), ap("k", lam("r", S, m)))
    here(old, S)
    here(new, S)
    here(after, S)
    assert count(raw(b, ("h", "u")), 0) == 1
    assert not uses(raw(b, ("h", "u")), {1})
    for decl, expected in [(DU, new), (DM, result(ap(lam("w", S, "z"), "u"))),
                           (D, old), (D0, after)]:
        local = under([("u", S), ("h", decl)], tree)
        local(m, expected)
        local(b, S)
        here(pi("h", decl, b), S)
        here(ap(lam("h", decl, b), actual), S)

    # W and V have the same fixed operator. Only V supplies a wrapped actual.
    de = ar(J, predicate(ap(lam("v", "X", lam("w", S, "v")), "x", S)))
    op = lam("h", DU, ar(S, b))
    w = ap(op, actual)
    here(w, S)
    call = raw(w, ("u",))
    for anchor in (de, D):
        extra = ap(identity(anchor), actual)
        v = ap(op, extra)
        under([], tree)(extra, anchor)
        here(v, S)
        before = raw(v, ("u",))
        assert count(before, 0) == 1 and call in steps(before)
        early = root(before)
        assert tree((), early)[0] == S and root(call) in steps(early)
        assert not uses(early, {0})
        under([("u", S), ("y", v)], tree)(lam("l", S, ap("y", S)))
    under([("u", S), ("y", w)], tree)(lam("l", S, ap("y", S)))
    direct = root(call)
    assert count(call, 0) == 1 and not uses(direct, {0})
    assert direct == replace(raw(ar(S, b), ("h",)), 0, raw(actual))
    # Here the root disappears iff the result has an outer product.
    # Enumeration includes reducing b while the root and its domain survive.
    erased = {t for t in descendants(call) if not uses(t, {0})}
    retained = {t for t in erased if t[0] == "app"}
    contracted = erased - retained
    assert contracted == descendants(direct)
    assert retained == {ap(("lam", last, v), raw(actual))
                        for v in descendants(raw(ar(S, b), ("h",)))}
    assert all(root(t) in contracted for t in retained)
    late = ap(("lam", last, raw(ar(S, b), ("h",))), raw(actual))
    assert tree((), direct)[0] == tree((), late)[0] == S
    return [len(retained), len(contracted)]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print(json.dumps({"literal": run(False), "delayed": run(True)}))
