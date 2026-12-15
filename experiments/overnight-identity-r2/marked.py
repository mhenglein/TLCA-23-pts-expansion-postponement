"""Two exact calls differing at a single leaf, §34. Only finite positive controls."""
import json

from arguments import identity
from boundary import steps
from check import S, ap, ar, lam, pi, raw, uses
from returns import H, I, bind, make_checker, redexes, under, weak_step


def descendants(t):
    seen = {t}
    todo = [t]
    while todo:
        for child in steps(todo.pop()):
            if child not in seen:
                seen.add(child)
                todo.append(child)
        if len(seen) > 1000:
            raise RuntimeError("small example bound exceeded")
    return seen


def count(t, k):
    if not isinstance(t, tuple):
        return int(t == k)
    mode, a, b = t
    return count(a, k) + count(b, k + (mode != "app"))


def example(effect, guarded):
    # A projection with no earlier parameter and one using the earlier one.
    fn = ar(S, S)
    c1 = ar(S, ar(S, S))
    t1 = ar(c1, c1)
    y2 = ar(S, ar(S, fn))
    c2 = ar(t1, y2)
    ds = [("c1", t1), ("c2", ar(c2, y2))]
    qs = [identity(c1), lam("h", c2, ap("h", identity(c1)))]
    # The payload is ordinary and closed. It has one actual beta step.
    body = {"drop": S, "copy": pi("y", "x", "x")}[effect]
    oper = lam("x", S, body)
    payload = ap(oper, S)
    ac = lam("u", S, lam("d", S, S))
    fc = lam("c1", t1, lam("u", S, lam("d", S, oper)))
    # The failing control keeps a mark at the outside only.
    w = "u" if guarded else S
    m = ap(ap("c2", fc, w, w), ap("c1", ac, w, w))
    k = bind(pi, ds, ar(S, S))
    b = bind(lam, ds + [("u", S)], m)
    d = ar(k, S)
    tree = make_checker()
    check = under([], tree)
    under(ds + [("u", S)], tree)(m, S)
    check(k, S)
    check(b, k)
    for q, (_, t) in zip(qs, ds, strict=True):
        check(q, t)
    check(payload, S)
    check(ap(b, *qs), fn)
    at = raw(ar(S, payload))
    answers = descendants(at)
    assert len(answers) == 2 and all(not uses(t[2], {0}) for t in answers)

    def run(last):
        r = lam("z", k, pi("u", S, ap("z", *qs, last)))
        g = lam("p", H, ap("p", d, r, b))
        start = ap(g, I)
        first = pi("u", S, ap(b, *qs, last))
        check(r, d)
        check(g, ar(H, S))
        check(start, S)
        check(first, S)
        assert not redexes(raw(g))
        u = raw(start)
        path = set()
        for _ in range(4):
            assert u[0] == "app" and steps(u) == {weak_step(u)}
            path.add(u)
            u = weak_step(u)
        assert u == raw(first) and count(u[2], 0) == int(last == "u")
        rest = descendants(u)
        assert answers <= rest
        return path | rest, {v for v in rest if not uses(v[2], {0})}, max(
            count(v[2], 0) for v in rest)

    a, free, maximum = run("u")
    z, _, other = run(S)
    assert other == 0
    common = a & z
    if guarded:
        assert free == answers == common
        assert maximum >= 4
    else:
        assert answers < common <= free
        assert maximum == 1
    for member in common:
        assert tree((), member)[0] == S
    return [len(a), len(z), maximum, len(common)]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print(json.dumps({effect: example(effect, True) for effect in ("drop", "copy")} |
                     {"outside_only": example("copy", False)}))
