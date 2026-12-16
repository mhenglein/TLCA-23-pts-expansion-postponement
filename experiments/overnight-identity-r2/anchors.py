"""Closed nonnormal domain with a normal exact argument. See §19."""
import json
from functools import cache

from arguments import extend
from boundary import steps
from check import S, ap, ar, lam, lift, pi, raw, replace
from fixed import down
from returns import bind, closed, make_checker, redexes, under

# A normal projection that delays substitution at the local type X.
PREFIX = [("X", S), ("f", ar("X", S)), ("x", "X")]
B = bind(pi, PREFIX, S)
R = bind(lam, PREFIX, ap("f", "x"))
TEST = PREFIX + [("g", pi("z", B, ap("z", "X", "f", "x")))]
ACTUAL = bind(lam, TEST, ap("g", R))


def param(t):
    return bind(pi, TEST, ap(t, "X", "f", "x"))


def output(t, a):
    k = pi("z", B, ar(param("z"), S))
    g = pi("z", B, pi("y", param("z"), ap("k", "z", "y")))
    return pi("k", k, pi("g", g, ap("k", t, a)))


F = lam("t", B, lam("a", param("t"), output("t", "a")))
M = pi("t", B, ar(param("t"), S))
X = ap(F, R, ACTUAL)
Y = output(R, ACTUAL)
U = lam("k", Y[2], lam("g", Y[3][2], ap("g", R, ACTUAL)))


@cache
def all_reducts(t):
    result = {t}
    for u in steps(t):
        result.update(all_reducts(u))
    return frozenset(result)


def run():
    if not __debug__:
        raise RuntimeError("assertions required")
    tree = make_checker()
    check = under([], tree)
    for expr, typ in ((R, B), (ACTUAL, param(R)), (U, Y), (F, M), (X, S), (Y, S)):
        check(expr, typ)
    assert not any(redexes(raw(t)) for t in (ACTUAL, U, R, F, Y))
    # X is the specialization of one normal expression at one normal argument.
    template = ap("w", R, ACTUAL)
    assert redexes(raw(template, ("w",))) == 0
    under([("w", M)], tree)(template, S)
    assert replace(raw(template, ("w",)), 0, raw(F)) == raw(X)
    annotation = raw(param(R))
    declared = tree((), raw(ACTUAL))[0]
    assert declared == annotation
    # Trace all independent choices. The nonnormal declaration has a redex
    # below four products even though its inhabitant is closed and normal.
    ts = all_reducts(annotation)
    assert len(ts) == 4
    assert all(down(declared, t) for t in ts)
    assert all(bool(redexes(v)) == bool(steps(v)) for v in ts)
    y = raw(Y)
    assert tree((), raw(U))[0] == y
    xs = all_reducts(raw(X))
    assert len(xs) == 6 and y in xs
    assert steps(raw(X)) == {raw(ap(lam("a", param(R), output(R, "a")), ACTUAL))}
    for x in xs:
        assert tree((), x)[0] == S
        assert down(x, y)
        if x not in (raw(X), y):
            assert x[1][1] in ts and y in steps(x)
        # Take an independently advanced declaration in the shorter product,
        # then substitute the actual at the common assignment Y.
        cod = ("pi", ("pi", lift(x), S), ap(0, 1))
        assert tree(extend((), x), cod)[0] == S
        end = replace(cod, 0, raw(U))
        assert tree((), end)[0] == S

    # A single fixed parameter may be used below arbitrary extra binders.
    before = pi("d", S, ap(lam("u", param(R), output(R, "u")), "z"))
    after = pi("d", S, output(R, "z"))
    kept = under([("z", param(R))], tree)
    kept(before, S)
    kept(after, S)
    before, after = (raw(t, ("z",)) for t in (before, after))
    assert not closed(after)
    assert all(down(t, after) for t in all_reducts(before))
    print(json.dumps({"annotation_states": len(ts), "declaration_states": len(xs),
                      "normal_argument": True, "fixed_variable": "pass"},
                     sort_keys=True))


if __name__ == "__main__":
    run()
