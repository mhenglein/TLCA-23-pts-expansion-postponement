"""§37. Exact projection types through a delayed comparison. Finite checks only."""
import json

from arguments import identity, normal
from check import S, ap, ar, lam, pi, raw, replace
from marked import descendants
from returns import bind, machine, make_checker, redexes, under, weak_step


def run():
    v = ar(S, S)
    h = ar(v, v)
    q = identity(v)

    def x(k):
        return ap(k, identity(S), S)

    def y(k):
        return ap(k, lam("x", S, S), S)

    first = [("k", h)]
    c = bind(pi, first, ar(S, x("k")))
    second = first + [("j", ar(c, ar(S, y("k"))))]
    j = lam("r", c, ap("r", q))
    exact = ar(c, ar(S, x(q)))
    wanted = ar(c, ar(S, y(q)))
    calls = ap("j", "u", "d")

    def probe(head, ret):
        return pi("u", c, pi("f", ar(ar(S, ret), S),
                             ap("f", lam("d", S, ap(head, "u", "d")))))

    old = probe("j", y("k"))
    now = probe(j, y(q))
    t = bind(pi, second, old)
    z = lam("m", t, ap("m", q, j))
    tree = make_checker()
    check = under([], tree)
    for term, typ in [(q, h), (c, S), (exact, S), (wanted, S), (j, exact),
                      (now, S), (t, S), (z, ar(t, now))]:
        check(term, typ)
    under(second, tree)(old, S)
    under(second + [("u", c), ("d", S)], tree)(calls, y("k"))
    under([("u", c), ("d", S)], tree)(ap(j, "u", "d"), x(q))
    assert all(not redexes(raw(a)) for a in (q, j, t, z))
    assert not redexes(raw(old, ("j", "k")))
    assert normal(raw(exact)) == normal(raw(wanted))
    assert raw(wanted) not in descendants(raw(exact))
    assert raw(exact) not in descendants(raw(wanted))
    instance = replace(replace(raw(old, ("j", "k")), 0, raw(j)), 0, raw(q))
    assert instance == raw(now)
    # This is the unsimplified third output and the literal final body
    # of a two-projection call in the fixed-identity family.
    start = raw(machine(second, old, [q, j], 0))
    current = start
    for _ in range(6):
        assert tree((), current)[0] == S
        current = weak_step(current)
    assert current == instance and tree((), current)[0] == S
    assert redexes(instance) > 0
    # The next head may reuse z as a projection. No normalization at now.
    assert tree((), raw(z))[0] == raw(ar(t, now))
    return {"application_steps": 6, "redexes_at_target": redexes(instance),
            "projections": 3, "third_result_still_exact": True}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print(json.dumps(run(), sort_keys=True))
