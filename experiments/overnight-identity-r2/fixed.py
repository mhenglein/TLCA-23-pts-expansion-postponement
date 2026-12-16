"""Two positive controls at the fixed type in §17. No test for absence of typings."""
import json
from functools import cache

from arguments import identity, root
from check import S, P, ap, ar, lam, lift, one_step, pi, raw, replace
from returns import A as LAST, D, D0, H, I, J, bind, make_checker, predicate
from returns import develop, redexes, under, weak_reaches, weak_step


@cache
def down(t, u):
    """Verify a forward path by congruence and weak-head steps, without joins."""
    if t == u:
        return True
    if (isinstance(t, tuple) and isinstance(u, tuple)
            and t[0] == u[0] and down(t[1], u[1]) and down(t[2], u[2])):
        return True
    v = weak_step(t)
    return v is not None and down(v, u)


def j(t):
    return predicate(ap(t, "X", "x"))


def domain(t):
    return ar(j(t), j(t))


def arg(t):
    return identity(j(t))


K = pi("t", H, ar(domain("t"), S))
R = lam("k", K, ap("k", I, LAST))
P0 = ar(S, S)
P1 = ar(P0, P0)
Q1 = identity(P0)
OLD = [("l", P1)]
LOCAL = [("t", H), ("h", domain("t"))]


def finished():
    """Insert the projection for the one conversion at h s e (l L) z."""
    family = lam("w", S, ar(S, "w"))
    scope = LOCAL + [("s", j("t")), ("z", S), ("d0", S)]
    lx = ap("l", family)
    tx = ap("t", S, "z")
    x = bind(pi, scope, ap(lx, tx))
    y = bind(pi, scope, ar(S, tx))
    pc = bind(pi, OLD, x)
    q2 = lam("u", pc, ap("u", Q1))
    prefix = OLD + [("c", ar(pc, y))]
    code = bind(lam, OLD + scope, ap("h", "s", S, lx, "z"))
    body = ap("c", code, "t", "h", "s", "z", S, S)

    def check(s_type, ret, value):
        return pi("s", s_type, pi("z", S, pi("k", ar(ar(S, ret), S),
                   ap("k", lam("d", S, value)))))

    e = check(j("t"), tx, body)
    k1 = bind(pi, prefix, K)
    b1 = bind(lam, prefix + LOCAL, e)
    program = bind(lam, LOCAL, ap("t", k1, b1, Q1, q2, "t", "h"))
    target = check(J, ap(identity(S), "z"), ap("h", "s", S, family, "z", S))

    tree = make_checker()
    assert under(prefix + LOCAL, tree)(e, S) == 0
    assert under([], tree)(b1, k1) == 0
    assigned, _ = tree((), raw(q2))
    requested = raw(ar(pc, y))
    # Both sides use l only under pc, which binds it. The right side ignores l.
    assert assigned != requested and down(assigned, requested)
    return program, target


def stopped():
    """A shorter product where the last type depends on the first actual."""
    value = ap("l", identity(S), S)
    y = ar(S, value)
    pc = bind(pi, OLD, y)
    a0 = ar(pc, y)
    a = ar(pc, ar(S, S))
    c = lam("u", pc, ap("u", Q1))
    prefix = OLD + [("z", a0)]

    def dep(d, v):
        return pi("b", ar(d, S), ap("b", v))

    et = dep(a0, ap("t", a0, "z"))
    yt = bind(pi, prefix, ar(S, et))
    pt = bind(pi, prefix, ar(ar(S, et), S))
    p0 = bind(pi, prefix, ar(ar(S, dep(a0, "z")), S))
    l0 = lam("w", a0, ar(S, dep(a0, "w")))
    family = lam("w", a, ar(S, dep(a, "w")))
    n = bind(lam, prefix + [("d", S)], ap("h", "s", a0, l0, "z", S))

    def check(s_type, p_type, value):
        return pi("s", s_type, pi("k", p_type, ap("k", Q1, c, value)))

    body = check(j("t"), pt, ap("t", yt, n, Q1, c))
    program = bind(lam, LOCAL, body)
    target = check(J, p0, lam("d", S, ap("h", "s", a, family, c, S)))

    tree = make_checker()
    assert under(LOCAL + [("s", j("t"))], tree)(n, yt) == 0
    assigned, _ = tree((), raw(c))
    assert assigned == replace(raw(a0, ("l",)), 0, raw(Q1))
    assert assigned != raw(a) and down(assigned, raw(a))
    # Unlike the unknown negative case, the actual instance has an R proof.
    assert under([], tree)(dep(a, c), S) == 0
    return program, target


def exercise(control):
    t, b = control()
    tree = make_checker()
    empty = under([], tree)
    for v, typ in ((K, S), (R, ar(K, S)), (I, H), (LAST, D0), (t, K)):
        assert redexes(raw(v)) == 0 and empty(v, typ) == 0

    def m(p):
        return ap(p, K, t, p, arg(p))

    def x(p):
        return ap(lam("h", domain(p), ar(S, ap(p, K, t, p, "h"))), arg(p))

    op = under([("p", H)], tree)
    assert op(m("p"), S) == op(x("p"), S) == 0
    xx, mm = raw(x("p"), ("p",)), raw(m("p"), ("p",))
    assert redexes(xx) == 1 and redexes(mm) == 0
    assert root(xx) == raw(ar(S, m("p")), ("p",))
    xi = replace(xx, 0, raw(I))
    assert xi == raw(x(I)) and root(xi) == raw(ar(S, m(I)))
    # The selected introduction for arg(I) keeps the nonnormal J[i] return.
    assert empty(x(I), S) == empty(m(I), S) == 1

    # The same term specializes along paths kept separate until the last call.
    g = lam("p", H, ap("p", ar(K, S), R, t))
    assert not redexes(raw(g)) and empty(g, ar(H, S)) == 0
    assert empty(ap(g, I), S) == empty(ap(t, I, LAST), S) == 0
    assert weak_reaches(raw(ap(g, I)), raw(ap(t, I, LAST)))
    assert down(raw(m(I)), raw(ap(t, I, LAST)))
    close = lam("h", D, b)
    w = ap(lam("h", D, ar(S, b)), LAST)
    assert down(raw(ap(t, I)), raw(close))
    assert down(xi, raw(w)) and empty(w, S) >= 0
    mixed = make_checker(other_output=raw(D))
    assert under([], mixed)(w, S) >= 0
    assert mixed((), raw(D))[0] == P
    instance = replace(raw(b, ("h",)), 0, raw(LAST))
    assert root(raw(w)) == ("pi", S, lift(instance))
    assert down(raw(ap(t, I, LAST)), instance)
    assert under([("h", D)], tree)(b, S) >= 0

    # In these controls both the changed declaration and the closed test pass.
    assert under([("h", D0)], tree)(b, S) >= 0
    assert tree((), instance)[0] == S
    # Track the last identity first intact and then contracted at s.
    at_s = ap(LAST, "s")
    at = under([("s", J)], tree)
    assert at(at_s, J) == at("s", J) == 0
    assert root(raw(at_s, ("s",))) == 0
    answer = lam("d", S, ap("y", S))
    assert under([("p", H), ("y", x("p"))], tree)(answer, ar(S, m("p"))) == 0
    assert under([("y", x(I))], tree)(answer, ar(S, m(I))) >= 0
    assert under([("y", w)], tree)(answer) >= 0
    return {"open_redexes": redexes(xx), "T_rank": empty(t, K),
            "identity_paths": "pass", "hidden_typing": "pass"}


def run():
    if not __debug__:
        raise RuntimeError("assertions required")
    j1 = predicate(ap(identity("X"), "x"))
    stages = [domain(I), ar(j1, j(I)), ar(J, j(I)), D, D0]
    for left, right in zip(stages, stages[1:]):
        assert one_step(raw(left), raw(right))
    assert not redexes(raw(D0)) and redexes(raw(D)) == 1
    assert down(raw(domain(I)), raw(ar(j1, J)))
    assert down(raw(ar(j1, J)), raw(D0))
    # Synchronous reduction skips the asymmetric declaration.
    mid = develop(raw(domain(I)))
    assert mid == raw(ar(j1, j1)) and develop(mid) == raw(D0)
    assert raw(D) not in (raw(domain(I)), mid, raw(D0))
    assert down(raw(arg(I)), raw(LAST))
    # Type the fixed domain at another output and reuse the mixed rule.
    other = make_checker(other_output=raw(D))
    assert other((), raw(D))[0] == P
    assert other((), raw(ar(D, S)))[0] == S
    print(json.dumps({f.__name__: exercise(f) for f in (finished, stopped)},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    run()
