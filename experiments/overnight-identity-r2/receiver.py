"""Controls for the normal declaration and lower arguments. No semantic oracle."""
import json

from anchors import all_reducts
from arguments import identity, normal
from boundary import steps
from check import S, P, ap, ar, head, lam, lift, one_step, pi, raw, replace
from fixed import down
from returns import bind, make_checker, redexes, under, weak_step


def cell(t, m, guard=False):
    used = ap(identity(t), m) if guard else m
    return pi("u", ar(ar(S, t), S), ap("u", lam("d", S, used)))


V = pi("T", S, ar("T", S))
v = lam("T", S, lam("m", "T", cell("T", "m")))
QB = ap("q", "b")
DELTA = [("B", S), ("q", ar("B", S)), ("b", "B"), ("m", QB)]


def w(guard):
    return lam("T", S, lam("m", "T", ar(S, cell("T", "m", guard))))


def y(z):
    return bind(pi, DELTA, ar(S, ap(z, QB, "m")))


def x(t):
    return bind(pi, DELTA, ap(t, QB, "m"))


X = pi("w", V, x("w"))
J = pi("z", V, bind(pi, DELTA, ar(ar(S, ap("z", QB, "m")), S)))
PROG = pi("z", V, ar(y("z"), S))


def receiver(guard):
    return lam("p", PROG, pi("x", X, ap("p", v, ap("x", w(guard)))))


def subject(guard):
    return lam("x", X, lam("d", S, ap("h", receiver(guard), "x", S)))


def fixtures():
    yield [], [], S
    yield [("i", ar(S, S)), ("j", S)], [lam("a", S, ar(S, "a")), S], ap("i", "j")
    # j has type 0, not the literal requested type (lambda a:0.a) 0.
    yield [("i", ar(S, S)), ("j", ap("i", S))], [identity(S), S], (
        pi("c", ar(ap("i", S), S), ap("c", "j")))


ANY = pi("D", S, "D")
Y0 = bind(pi, DELTA, ar(S, cell(QB, "m")))
HIT = pi("p", PROG, pi("z", V, pi("y", y("z"), ap("p", "z", "y"))))
ATOM = ap("o", Y0)
OBS = lam("p", PROG, pi("o", ANY, ap("p", v, ATOM)))


def fixed_context(body, program):
    # Drop z first. The remaining variable is y, then o.
    def image(t):
        return replace(replace(t, 1, raw(v)), 0, raw(ATOM, ("o",)))

    tree = make_checker()
    old = raw(body, ("y", "z"))
    new = image(old)
    call = raw(ap(program, v, ATOM), ("o",))
    assert weak_step(weak_step(call)) == ("pi", S, lift(new))
    assert head(call) == ("pi", S, lift(new))
    assert head(raw(ap(OBS, program))) == ("pi", raw(ANY), call)
    anchor = raw(ANY)
    applied = raw(ap("o", HIT, program, v, ATOM, S), ("o",))
    assert tree((anchor,), applied)[0] == new
    old_ctx = (lift(raw(y("z"), ("z",))), raw(V))
    states = all_reducts(old)
    assert len({image(t) for t in states}) == len(states)
    assert {image(t) for t in states} == all_reducts(new)
    assert len(all_reducts(applied)) == len(states)
    for t in states:
        assert {image(u) for u in steps(t)} == steps(image(t))
        assert tree(old_ctx, t)[0] == S
        assert tree((anchor,), image(t))[0] == S
    for t in all_reducts(applied):
        assert tree((anchor,), t)[0] in all_reducts(new)
    return [len(states), sum(len(steps(t)) for t in states)]


def run_one(ds, actual, expr):
    carrier = bind(pi, ds, S)
    family = bind(pi, ds, expr)
    pick = lam("s", carrier, ap("s", *actual))
    code = bind(lam, ds, expr)
    value = ap("a", *actual)
    inputs = (carrier, pick, code, value)

    def test(z, op):
        tag = lam("d", S, ap(op, *inputs, S))
        return pi("a", family, pi("j0", J, ap("j0", z, *inputs, tag)))

    generic = test("z", "y")
    outer = lam("z", V, pi("y", y("z"), generic))
    program = lam("z", V, lam("y", y("z"), ar(S, generic)))
    declaration = pi("r", ar(PROG, S), ap("r", program))
    last = pi("y", bind(pi, DELTA, ar(S, cell(QB, "m"))), test(v, "y"))
    assert not any(redexes(raw(t)) for t in (outer, program, declaration, last))
    for sort in (S, P):
        tree = make_checker(other_output=raw(last) if sort == P else None)
        base = under([], tree)
        base(family, S)
        base(pick, ar(carrier, S))
        base(code, carrier)
        base(outer, ar(V, S))
        base(program, PROG)
        base(declaration, S)
        base(last, sort)
        before = raw(ap(outer, v))
        for i in range(3):
            assert tree((), before)[0] == S and redexes(before) == 1
            nxt, = steps(before)
            assert one_step(before, nxt)
            before = nxt
        assert before == raw(last) and not steps(before)

        # Check the literal types under the supply, including an inexact one.
        spec = raw(ap(pick, code))
        tracked, _ = tree((raw(family),), raw(value, ("a",)))
        assert down(spec, tracked)
        if ds and ds[-1][1] == ap("i", S):
            required = raw(ap(actual[0], S))
            assert not down(raw(S), required)
            assert down(required, raw(S))
        local = under([("h", declaration)], tree)
        for guarded in (False, True):
            r = receiver(guarded)
            op = ap("x", w(guarded))
            ret = test(v, op)
            assignment = pi("x", X, ar(S, ret))
            base(r, ar(PROG, S))
            base(ap(r, program), S)
            local(subject(guarded), assignment)
            base(assignment, S)
            assert redexes(raw(ret, ("x",))) == int(guarded)
            first = raw(ap(r, program))
            first = weak_step(first)
            assert first == raw(pi("x", X, ap(program, v, op)))
            assert weak_step(first) is None
            second = first[2]
            for _ in range(2):
                second = weak_step(second)
            assert second == raw(ar(S, ret), ("x",)) and weak_step(second) is None
            assert down(raw(assignment), raw(pi("x", X, ar(S, test(v, ap("x", w(False)))))))
            unwrapped = raw(ap(op, *inputs, S), ("a", "x"))
            result, _ = tree((raw(family), raw(X)), unwrapped)
            expected = raw(cell(ap(pick, code), value, guarded), ("a", "x"))
            assert result == expected
            assert head(raw(ap(w(guarded), ap(pick, code), value), ("a",))) == (
                raw(ar(S, cell(ap(pick, code), value, guarded)), ("a",)))
    assert fixed_context(generic, program) == [1, 0]
    return len(ds)


def moving():
    # Independently reduce a declaration and the two occurrences of m.
    typ = ap(identity(S), S)
    value = ap(identity(S), "a")
    inputs = (S, identity(S), S, value)

    def body(op, z):
        inner = lam("d", S, ap(op, *inputs, S))
        return pi("a", typ, pi("j0", J, ap("j0", z, *inputs, inner)))

    outer = lam("z", V, pi("y", y("z"), body("y", "z")))
    prog = lam("z", V, lam("y", y("z"), ar(S, body("y", "z"))))
    decl = pi("r", ar(PROG, S), ap("r", prog))
    last = pi("y", bind(pi, DELTA, ar(S, cell(QB, "m"))), body("y", v))
    tree = make_checker()
    results = {}
    for key, t, target in (("call", ap(outer, v), S), ("declaration", decl, S),
                           ("last", last, S), ("program", prog, PROG)):
        states = all_reducts(raw(t))
        assert all(tree((), u)[0] == raw(target) for u in states)
        results[key] = len(states)
    assert results["last"] == 8 and raw(last) in all_reducts(raw(ap(outer, v)))
    # The cell has its own copies of M and m.
    cs = all_reducts(raw(cell(typ, value), ("a",)))
    for domain in all_reducts(raw(typ)):
        for p in cs:
            assert tree((domain,), p)[0] == S
    results["cell_with_domain"] = len(cs) * len(all_reducts(raw(typ)))
    results["context_graph"] = fixed_context(body("y", "z"), prog)
    return results


def run():
    if not __debug__:
        raise RuntimeError("assertions required")
    base = under([], make_checker())
    for t in (V, X, J, PROG, HIT, Y0, ANY):
        assert not redexes(raw(t))
        base(t, S)
    base(v, V)
    base(OBS, ar(PROG, S))
    assert not steps(raw(OBS))
    # Active use of z does create steps, unlike the two fixed slots.
    assert not steps(raw(ap("z", S, S), ("y", "z")))
    assert steps(raw(ap(v, S, S)))
    assert not steps(raw(v))
    requested = raw(y(v))
    for guarded in (False, True):
        base(w(guarded), V)
        actual = raw(x(w(guarded)))
        assert normal(actual) == normal(requested)
        assert not down(actual, requested)
    for mk in (w, receiver, subject):
        env = ("h",) if mk is subject else ()
        old, new = raw(mk(True), env), raw(mk(False), env)
        assert steps(old) == {new} and not steps(new)
    print(json.dumps({"supply_lengths": [run_one(*f) for f in fixtures()],
                      "sort_choices": 2, "forced_steps": 3, "subject_steps": 1,
                      "products_after": [1, 2], "moving": moving()}, sort_keys=True))


if __name__ == "__main__":
    run()
