"""Finite checks for the common-context construction in §33. No search."""
import json

from anchors import B, PREFIX, R
from arguments import AX, RU
from boundary import steps
from check import P, S, ap, ar, lam, pi, raw, replace, uses
from returns import bind, make_checker, redexes, under


def paths(p, extra_mixed):
    # Allow a third sort 2 without an outgoing axiom and an extra output.
    # The new marker has a fresh classifier c. The tail has sort 0.
    old = {S, P, "2"}
    base = RU | {(S, S, "2")}
    a, c, b = "a", "c", "b"
    ax = AX | {(a, c)}
    rules = base | {(S, c, b), (p, b, S)}
    if extra_mixed:
        # Wrong order: impose mixing on the old 0 after adding the marker.
        rules |= {(S, t, S) for t in (a, c, b)}
    assert all(z in old for x, z in ax if x in old)
    assert {row for row in rules if set(row[:2]) <= old} == base
    # Enumerate all matching pairs of rule instances for this marker.
    options = {(j, k, l, o) for tag, i in ax if tag == a
               for j, q, k in rules if q == i
               for l, t, o in rules if t == k}
    if not extra_mixed:
        assert options == {(S, b, p, S)}
    else:
        assert (S, S, S, S) in options and (S, b, p, S) in options
    return len(options)


def pairs():
    # Every syntax occurrence of C is the same de Bruijn template instance.
    # The sorts for X and f can be selected independently.
    generic = ap("C", "X", "f", "x")
    early = ap(R, "X", "f", "x")
    target = ap("f", "x")
    verify = make_checker()

    def context(c, param):
        return ([("C", B)] if param else []) + PREFIX + [("h", ar(S, c))]

    def query(c, arg):
        return pi("k", ar(ar(S, c), S),
                  ap("k", lam("d", S, ap("h", arg))))

    for c, param in [(generic, True), (early, False), (target, False)]:
        env = context(c, param)
        names = tuple(k for k, _ in reversed(env))
        verify_term = under(env, verify)
        for a in (S, "X"):
            verify_term(ap("h", a), c)
            verify_term(query(c, a), S)
            if c != early:
                assert not redexes(raw(query(c, a), names))
    # The whole probe is normal before supplying C.
    form = bind(pi, context(generic, True),
                ar(query(generic, S), ar(query(generic, "X"), S)))
    under([], verify)(form, S)
    under([], verify)(R, B)
    assert not redexes(raw(form))
    assert not redexes(raw(R))
    names = tuple(k for k, _ in reversed(PREFIX))
    full = raw(ar(S, generic), names + ("C",))
    actual = raw(ar(S, early), names)
    assert replace(full, len(names), raw(R)) == actual
    # Under the unused arrow binder, only index 0 may be substituted freely
    # in the local test. With all prefix binders still frozen into a term,
    # X is also in the substitutable range.
    end = raw(ar(S, target), names)
    local, global_ = [], []
    t = actual
    while t != end:
        # Peel the left spine of the sole redex.
        u = t[2]
        while u[0] == "app":
            u = u[1]
        assert u[0] == "lam" and not redexes(u[1])
        local.append(not uses(u[1], {0}))
        global_.append(not uses(u[1], set(range(len(names) + 1))))
        assert len(steps(t)) == 1
        t, = steps(t)
        assert len(local) <= 3
    assert local == [True] * 3
    assert global_ == [True, False, False]
    assert (S, P) in AX and (S, S, P) in RU
    return local, global_


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    a, b = pairs()
    print(json.dumps({"local_stable": a, "whole_stable": b,
                      "queries": 2, "marker_rules": [paths(p, False) for p in (S, P, "2")],
                      "wrong_order": paths(P, True)}))
