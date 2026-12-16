"""Section 20. Earlier declarations and identities exposed by other erasures."""
import json
from functools import cache

from anchors import all_reducts
from arguments import identity
from boundary import steps
from check import S, P, ap, ar, head, lam, pi, raw, replace
from fixed import down
from returns import J, develop, make_checker, predicate, redexes, under


@cache
def uses(t, i):
    if not isinstance(t, tuple):
        return t == i
    k, u, v = t
    return uses(u, i) or uses(v, i + (k != "app"))


def drops(f):
    return (isinstance(f, tuple) and f[0] == "lam" and
            (f[2] == 0 or not uses(f[2], 0)))


@cache
def erase(t):
    if not isinstance(t, tuple):
        return t
    k, u, v = t
    f, a = erase(u), erase(v)
    if k == "app" and drops(f):
        return replace(f[2], 0, a)
    return k, f, a


@cache
def deletions(t):
    if not isinstance(t, tuple):
        return frozenset()
    k, f, a = t
    opts = {(k, v, a) for v in deletions(f)} | {(k, f, v) for v in deletions(a)}
    if k == "app" and drops(f):
        opts.add(replace(f[2], 0, a))
    return frozenset(opts)


def delayed_predicate(n):
    t, ops = "X", []
    for _ in range(n):
        ops.append(identity(t))
        t = ar(t, t)
    return predicate(ap(*reversed(ops), "x"))


def hidden(j):
    return ap(lam("_", S, ar(S, j)), S)


def transferred(n):
    j = delayed_predicate(n)
    w, v = hidden(J), hidden(j)
    y = ap(identity(v), "y")

    def store(z):
        return pi("k", ar(ar(S, j), S), ap("k", lam("u", S, ap(z, S))))

    family = lam("z", v, ar(S, store("z")))
    test = lam("r", S, ap("h", v, family, "y", S))
    assert raw(delayed_predicate(1)) == raw(predicate(ap(identity("X"), "x")))
    for other in (None, raw(j)):
        tree = make_checker(other_output=other)
        under([], tree)(j, S if other is None else P)
        under([], tree)(v, S)
        under([], tree)(w, S)
        before = under([("y", w), ("h", delayed_predicate(1))], tree)
        after = under([("y", w), ("h", J)], tree)
        before(test, ar(S, store(y)))
        after(test, ar(S, store("y")))
        inside = under([("y", w)], tree)
        inside(y, v)
        inside("y", w)
        inside(store(y), S)
        inside(store("y"), S)
        ez = erase(raw(store(y), ("y",)))
        assert tree((raw(w),), ez)[0] == S
        assert ez == erase(raw(store("y"), ("y",)))
    assert not redexes(raw(J))
    old, new = raw(v), raw(w)
    assert head(old) == raw(ar(S, j)) and head(new) == raw(ar(S, J))
    assert old != new and old not in all_reducts(new)
    assert down(old, new) and erase(old) == erase(new) == raw(ar(S, J))
    chain = raw(j)
    for _ in range(n):
        assert len(steps(chain)) == len(deletions(chain)) == 1
        assert develop(chain) in deletions(chain)
        chain = develop(chain)
    assert chain == raw(J)


def limits():
    # The old operand cannot take the erased result, even though
    # application to e restores the literal assignment e in this example.
    k = ar(S, S)
    v = ap(lam("x", S, ar("x", S)), S)
    assert erase(raw(v)) == raw(v) and head(raw(v)) == raw(k)
    assert all_reducts(raw(k)) == {raw(k)}
    test = under([("y", k)], make_checker())
    guarded = ap(identity(v), "y")
    test(guarded, v)
    test("y", k)
    test(lam("d", S, guarded), ar(S, v))
    test(lam("d", S, "y"), ar(S, k))
    test(lam("d", S, ap(guarded, S)), ar(S, S))
    test(lam("d", S, ap("y", S)), ar(S, S))

    # A mismatch that the C074 tail really has to cover on this choice.
    # Its root uses a closed normal domain, so C074 can contract it.
    assert not down(erase(raw(k)), erase(raw(v)))
    assert down(erase(raw(v)), erase(raw(k)))


def paths():
    # Delayed identity, newly vacuous binder, an annotation mentioning its
    # parameter, and a competing contraction which copies a selected call.
    iw = identity(S)
    delay = ap(identity(ar(S, S)), iw)
    disappear = ap(lam("x", S, ap(lam("_", S, iw), "x")), S, S)
    annotation = ap(lam("x", S, lam("t", "x", "t")), ap(iw, S))
    duplicate = ap(lam("x", S, pi("u", "x", "x")), ap(iw, S))
    assert erase(raw(disappear)) == S
    assert uses(raw(annotation)[1][2], 0) and not drops(raw(annotation)[1])
    assert head(erase(raw(annotation))) == raw(iw)
    terms = (ap(delay, S), disappear, annotation, duplicate, delayed_predicate(4))
    states, edges = set(), 0
    for term in terms:
        states.update(all_reducts(raw(term)))
    for t in states:
        e = erase(t)
        assert e in all_reducts(t) and erase(e) == e
        assert deletions(t) <= steps(t)
        assert bool(deletions(t)) == (e != t)
        assert all(erase(u) == e for u in deletions(t))
        assert all(erase(u) in all_reducts(e) for u in steps(t))
        edges += len(steps(t))
    return len(states), edges


def run():
    if not __debug__:
        raise RuntimeError("assertions required")
    for n in range(1, 7):
        transferred(n)
    limits()
    states, edges = paths()
    print(json.dumps({"chains": [1, 2, 3, 4, 5, 6], "sort_choices": 2,
                      "raw_states": states, "raw_steps": edges,
                      "direction_control": "pass"}, sort_keys=True))


if __name__ == "__main__":
    run()
