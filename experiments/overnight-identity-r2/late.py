"""§36. Late products in two dependency chains. Explicit R choices, no EP search."""
import json

from arguments import identity, normal
from check import S, ap, ar, lam, one_step, pi, raw, replace
from fixed import down
from returns import make_checker, redexes, under, weak_step

K = ar(S, S)
A = ap(lam("q", S, ar("q", S)), S)
P = pi("X", S, ar(ar("X", S), S))
BUILD = lam("X", S, lam("F", ar("X", S), pi("x", "X", ap("F", "x"))))
FAM = lam("k", K, pi("y", S, ap("k", "y")))
Z = pi("X", S, pi("F", ar("X", S), pi("p", P, ap("p", "X", "F"))))
T = ap(BUILD, A, FAM)
U = pi("x", K, pi("y", S, ap("x", "y")))
HEAD = ap("z", A, FAM, BUILD)
LEFT = lam("v", S, pi("w", S, "v"))
RIGHT = lam("v", S, pi("w", S, "w"))


def product(t):
    """Stop at the first product without simplifying its fields."""
    for i in range(12):
        if isinstance(t, tuple) and t[0] == "pi":
            return t, i
        t = weak_step(t)
        if t is None:
            raise AssertionError("stuck")
    raise RuntimeError("bounded head check inconclusive")


def delay(a):
    return ap(lam("d", S, a), S)


def run():
    tree = make_checker()
    closed = under([], tree)
    for t, a in [(K, S), (A, S), (BUILD, P), (FAM, ar(K, S)), (Z, S),
                 (T, S), (LEFT, K), (RIGHT, K), (U, S)]:
        closed(t, a)
    assert not redexes(raw(Z)) and not redexes(raw(U))
    assert raw(A)[0] == "app" and normal(raw(A)) == raw(K)
    # A lambda can only have a product assignment here, never the raw A.
    assert raw(LEFT)[0] == raw(RIGHT)[0] == "lam"
    top, n = product(raw(T))
    assert (top, n) == (raw(pi("x", A, ap(FAM, "x"))), 2)
    assert down(top, raw(U))
    # Before specialization neither the first nor the second product is visible.
    for expr, env in [(ap("p", "X", "F"), ("p", "F", "X")),
                      (ap("F", "x"), ("x", "F", "X"))]:
        t = raw(expr, env)
        assert t[0] == "app" and not redexes(t) and weak_step(t) is None

    check = under([("z", Z)], tree)
    check(HEAD, T)
    counts = []
    for args in [(LEFT, K, S, S), (RIGHT, S, K, S)]:
        # Assignment changes along a given list. Test both an earlier path
        # at e on every argument and the same U below the initial T.
        early, actual, shared = raw(delay(T)), raw(T), raw(U)
        assert one_step(early, actual)
        call = HEAD
        record = []
        for a in args:
            arg, wrapped = raw(a), raw(delay(a))
            assert one_step(wrapped, arg)
            x, _ = product(early)
            y, cost = product(actual)
            z, _ = product(shared)
            record.append(cost)
            typ = tree((), arg)[0]
            assert normal(typ) == normal(x[1]) == normal(y[1]) == normal(z[1])
            early = replace(x[2], 0, wrapped)
            actual = replace(y[2], 0, arg)
            shared = replace(z[2], 0, arg)
            assert down(early, actual) and down(actual, shared)
            call = ap(call, a)
            assert tree((raw(Z),), raw(call, ("z",)))[0] == actual
            assert tree((), shared)[0] == S
            check(lam("d", S, call))
        assert actual == shared == S
        counts.append(record)
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print(json.dumps({"head_steps": run()}))
