"""Positive controls for the hidden return in §§21–22. No semantic oracle."""
import json

from anchors import all_reducts
from arguments import identity
from boundary import steps
from check import S, P, ap, ar, head, lam, pi, raw
from erase import erase, hidden
from fixed import down
from returns import J, bind, make_checker, redexes, under, weak_step


def arrow(a, t):
    return ar(a, ar(S, t))


def result(a, t, f, guarded):
    call = ap(f, "x", S)
    if guarded:
        call = ap(identity(t), call)
    return pi("k", ar(ar(a, t), S), ap("k", lam("x", a, call)))


DECLS = [("A", S), ("T", S), ("f", arrow("A", "T"))]
Q = bind(pi, DECLS, S)


def observer(guarded):
    return bind(lam, DECLS, ar(S, result("A", "T", "f", guarded)))


def body(guarded):
    return ap("h", observer(guarded), S)


def sample(w, m, n):
    assert head(raw(w)) == raw(ar(S, n)) and down(raw(m), raw(n))
    i = identity(w)
    h = pi("w", Q, ap("w", w, m, i))
    new = result(w, m, i, False)
    tail = ap(observer(False), w, m, i)
    assert raw(w) != raw(ar(S, m))
    assert down(raw(ar(w, w)), raw(ar(w, ar(S, n))))
    assert down(raw(arrow(w, m)), raw(ar(w, ar(S, n))))
    for sort in (S, P):
        # Choose a different formation output on the unguarded product.
        tree = make_checker(other_output=raw(new) if sort == P else None)
        base = under([], tree)
        test = under([("h", h)], tree)
        base(h, S)
        base(i, ar(w, w))
        base(new, sort)
        base(ar(S, new), S)
        for guarded in (True, False):
            r = observer(guarded)
            t = result(w, m, i, guarded)
            p = ap(r, w, m, i)
            u = ap("h", r)
            b = body(guarded)
            z = lam("d", S, b)
            base(r, Q)
            base(p, S)
            test(u, p)
            test(b, t)
            test(z, ar(S, t))
            assert down(raw(p), raw(tail))
            assert down(raw(t), raw(new))
            assert down(raw(ar(S, t)), raw(ar(S, new)))
            raw_call = raw(p)
            # Only weak-head steps. The arguments may separately reduce.
            for _ in range(3):
                raw_call = weak_step(raw_call)
                assert raw_call is not None and tree((), raw_call)[0] == S
            assert raw_call == raw(ar(S, t)) and weak_step(raw_call) is None
            subject = raw(z, ("h",))
            endpoint = raw(lam("d", S, body(False)), ("h",))
            assert steps(subject) == ({endpoint} if guarded else set())
            assert not steps(endpoint)

    # Check annotation and lookup independently. All examples here normalize.
    # In each state this checks one selected assignment, not all R derivations.
    original = raw(ap(i, "x", S), ("x",))
    count = 0
    for u in all_reducts(raw(w)):
        for t in all_reducts(original):
            typ, _ = tree((u,), t)
            assert typ in all_reducts(raw(n))
            count += 1
    return count


def probe():
    # A positive instance with no identity or vacuous deletion at the probe.
    env = [("X", S), ("F", ar("X", S)), ("x", "X")]
    hard = bind(pi, env, ap(lam("z", "X", ap("F", "z")), "x"))
    assert steps(raw(hard)) == {raw(J)}
    assert erase(raw(hard)) == raw(hard)
    w, v = hidden(J), hidden(hard)
    assert erase(raw(v)) == raw(ar(S, hard))
    assert erase(raw(w)) == raw(ar(S, J))
    tree = make_checker()
    base = under([], tree)
    base(v, S)
    base(w, S)
    scope = under([("y", w)], tree)
    scope(lam("d", S, ap("y", S)), ar(S, J))
    scope(lam("d", S, ap(identity(v), "y", S)), ar(S, hard))


def run():
    if not __debug__:
        raise RuntimeError("assertions required")
    assert not redexes(raw(Q))
    assert redexes(raw(observer(True))) == 1
    assert steps(raw(observer(True))) == {raw(observer(False))}
    assert not steps(raw(observer(False)))
    assert erase(raw(observer(True))) == raw(observer(False))
    probe()
    tests = []
    for n in (S, J, ap(identity(S), S)):
        w = ap(lam("v", S, ar(S, "v")), n)
        m = ap(identity(S), n)
        tests.append(sample(w, m, n))
    print(json.dumps({"lookup_call_pairs": tests, "sort_choices": 2,
                      "probe": "pass", "subject_steps": 1}, sort_keys=True))


if __name__ == "__main__":
    run()
