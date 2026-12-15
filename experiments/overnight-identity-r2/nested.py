"""Two nested one-step choices in §42. Finite positive controls only."""
import json

from arguments import identity
from check import ap, ar, lam, one_step, pi, raw
from fixed import down
from fork import E, J, JP, L, TAKE, cell, e, i, infer_control, pair, read, sample
from returns import weak_step

BOTH = pair(E, E)
RIGHT = pair(L, E)
NEITHER = pair(L, L)


def demand(p, y):
    a = ap(y, TAKE[0])
    f = lam("l", E, ar(e, sample("l")))
    goal = sample(ap(identity(E), a))
    arg = lam("db", e, ap(p, "sb", E, f, a, e))
    return pi("sb", J, pi("kb", ar(ar(e, goal), e), ap("kb", arg)))


def fields(p, y, keep):
    o = ap(lam("b", E, demand("b", y)), p)
    return pair(cell(demand(p, y) if keep else None, o), sample(ap(y, TAKE[1])))


def wrapper(p, w, keep):
    return ap(lam("a", RIGHT, fields(p, "a", keep)), w)


def domain(p, expose=False, keep=True):
    body = fields(p, "w", keep) if expose else wrapper(p, "w", keep)
    return pi("w", BOTH, body)


def test_left(v):
    return pi("t", NEITHER, read(ap(v, "t"), 0))


def test_right(p, v):
    typ = ar(ar(e, wrapper(p, "t", False)), e)
    return pi("t", NEITHER, pi("kr", typ, ap("kr", lam("dr", e, ap(v, "t")))))


def family(p):
    return lam("m", domain(p), ar(test_left("m"), test_right(p, "m")))


def output(p, cast):
    b = domain(p)
    w = ap(identity(b), "m") if cast else "m"
    return pi("m", b, ap(family(p), w))


def run():
    check, _ = infer_control({})
    for x, y in [(BOTH, RIGHT), (RIGHT, NEITHER), (E, L)]:
        assert one_step(raw(x), raw(y))
    a = domain(i)
    left = domain(i, expose=True)
    right = domain(i, keep=False)
    joint = domain(i, expose=True, keep=False)
    corners = [a, left, right, joint]
    assert len(set(map(raw, corners))) == 4
    for x, y in [(a, left), (a, right), (left, joint), (right, joint)]:
        assert one_step(raw(x), raw(y))
    assert weak_step(raw(a)[2]) == raw(left)[2]
    assert weak_step(raw(right)[2]) == raw(joint)[2]
    for typ in corners:
        check([], typ, e)
    check([("p", E)], domain("p"), e)
    check([("p", E)], family("p"), ar(domain("p"), e))
    check([("m", left)], test_left("m"), e)
    check([("m", right)], test_right(i, "m"), e)

    # In this positive example the input C is also available at L.
    # The proposed bad first product therefore has an R typing.
    for bit in (True, False):
        t = output(i, bit)
        connection = ap(lam("p", E, output("p", bit)), i)
        assert weak_step(raw(connection)) == raw(t)
        check([], connection, e)
        check([], t, e)
    call = ap(lam("p", E, ap("h", domain("p"), family("p"))), i)
    m = lam("d", e, call)
    chosen = pi("m", left, ar(test_left("m"), test_right(i, ap(identity(right), "m"))))
    assert down(raw(output(i, True)), raw(chosen))
    env = ("d", "h")
    old = raw(output(i, True), env)
    change, used = infer_control({old: raw(chosen, env)})
    change([("h", JP)], m, ar(e, chosen))
    assert used == {old}
    check([("h", J)], m, ar(e, output(i, False)))
    return {"distinct_corners": 4, "beta_edges": 4, "nested": True,
            "old_split_introduction": True, "changed_term_typed": True}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print(json.dumps(run(), sort_keys=True))
