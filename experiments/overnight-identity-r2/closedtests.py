"""§§66–67. Keep the neutral heads as variables, then specialize exactly."""
import json

from arguments import context, identity
from boundary import steps
from check import S as e, ap, ar, lam, pi, raw
from closecontext import S, realizer
from predicate import G, H, M, d1, d2, g, pack
from returns import I, bind, redexes, under
from selector import cone, tree


def last_change():
    def decl(j):
        end = ap(identity("X"), "x") if j else "x"
        return bind(pi, [("X", e), ("F", ar("X", e)), ("x", "X")], ap("F", end))

    def run(h):
        r = ap(h, e, lam("t", e, ar(e, "t")), "z", e)
        return pi("z", e, pack(ap(identity(e), "z"), r))

    old, new = decl(True), decl(False)
    assert steps(raw(old)) == {raw(new)}
    for j in (old, new):
        under([("h", j)], tree)(run("h"), e)
    ds = [("o", S)]
    c, names = context(ds)
    left, right = (raw(run(realizer(j)), names) for j in (old, new))
    assert right in steps(left)
    assert all(tree(c, t)[0] == e for t in cone(left))
    return len(cone(left)), len(cone(right))


# A fixed normal representative with a convertible, independently delayed instance.
code = ap("p", G, g, "p")
g1 = lam("p", H, pack(e, code))
tel = [("j", G), ("w", H), ("z", ap("j", "w"))]
B = bind(pi, tel, e)
R = pi("f", B, bind(pi, tel, ap("f", "j", "w", "z")))
F = bind(lam, tel, ar(e, ap("c", pack(ap("j", "w"), "z"))))
nu = ap("o", R, F, g, I, M, e)
N = pack(M, M)


def test(indexed):
    def family(t):
        return ap("c", t) if indexed else t

    ds = [("c", ar(e, e)), ("o", S)] if indexed else []
    ctx, ns = context(ds)
    x, u = (g1, nu) if indexed else (g, M)
    t = family(ap("j", "w"))
    i = lam("X", e, identity(family("X")))
    P = pi("X", e, ar(family("X"), family("X")))
    args = [("j", G), ("w", H), ("z", t), ("r", ar(e, e))]

    def decl(z):
        return bind(pi, args, ap("r", pack(t, z)))

    def call(r):
        return ap("h", x, I, u, r)

    a = ap(call(d1), e)
    m = lam("d", e, a)
    b = ap(call(d2), m)
    D = lam("p", P, pi("h", decl(ap("p", ap("j", "w"), "z")), b))
    final = pi("h", decl("z"), b)
    val = under(ds, tree)
    val(i, P)
    val(D, ar(P, e))
    val(final, e)
    under(ds+[("h", decl("z"))], tree)(a, pack(family(ap(x, I)), u))
    before = raw(ap(D, i), ns)
    after = raw(final, ns)
    all_states = cone(before)
    assert after in all_states and all(tree(ctx, w)[0] == e for w in all_states)
    assert len(all_states) == 4 * len(cone(raw(u, ns)))**2
    if indexed:
        # This term has type e, not the type code itself. A prospective g1
        # with pack(code,code) would fail even ordinary generic typing.
        under([("p", H)], tree)(code, e)
        unfilled = raw(code, ("p",))
        assert not redexes(unfilled) and unfilled != e
        val(nu, family(N))
        val(g1, G)
        assert not redexes(raw(g1))
        early, late = raw(ap(g1, I)), raw(N)
        assert early not in cone(late) and late not in cone(early)
        assert raw(pack(e, M)) in cone(late) & cone(early)
        for t1 in cone(raw(nu, ns)):
            assert tree(ctx, t1)[0] in cone(raw(family(N), ns))
    return len(all_states), len(cone(after))


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(dict(change=last_change(), original=test(False), indexed=test(True)),
                     sort_keys=True))
