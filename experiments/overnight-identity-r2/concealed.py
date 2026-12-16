"""§43. One written use, two calls through its declaration. Positive checks."""
import json

from arguments import identity
from check import ap, ar, head, lam, one_step, pi, raw, replace
from fixed import down
from fork import E, J, JP, e, i, infer_control, sample
from nested import domain, test_left, test_right
from returns import weak_step


def use(p, z):
    return ar(test_left(z), test_right(p, z))


B = pi("T", e, ar(ar("T", e), ar("T", e)))


def selector(cast=False, consume=False):
    a = ap(identity("T"), "x") if cast else "x"
    out = ap("f", a)
    return lam("T", e, lam("f", ar("T", e), lam("x", "T",
               ar(out, e) if consume else out)))


def callback(p):
    return ap(lam("b", E, lam("x", domain("b"), ar(e, use("b", "x")))), p)


def store(p, z):
    return pi("j", B, ap("j", domain(p, keep=False), callback(p), z))


def wrapped(p, z, inside=False):
    thunk = lam("d", e, ap("u", selector(cast=inside), e))
    return pi("u", store(p, z), ap("u", selector(consume=True), thunk))


def family(p):
    return lam("v", domain(p), wrapped(p, "v"))


def output(p, mark):
    a = domain(p)
    arg = ap(identity(a), "v") if mark else "v"
    return pi("v", a, ap(family(p), arg))


def occurrences(t, j=0):
    if not isinstance(t, tuple):
        return int(t == j)
    k, a, b = t
    return occurrences(a, j) + occurrences(b, j + (k != "app"))


def run():
    first = domain(i, expose=True)
    second = domain(i, keep=False)
    marked = ap(identity(second), "v")
    old = pi("v", first, wrapped(i, marked))
    new = pi("v", first, wrapped(i, "v"))
    open_env = ("v",)
    u = raw(use(i, marked), open_env)
    split = raw(ar(test_left("v"), test_right(i, marked)), open_env)
    assert occurrences(raw(old)[2]) == occurrences(raw(new)[2]) == 1
    assert occurrences(u) == occurrences(split) == 2
    assert one_step(raw(old), raw(new))
    assert one_step(u, split)
    assert one_step(raw(selector(cast=True)), raw(selector()))
    assert head(raw(ap(selector(), second, callback(i), marked), open_env)) == (
        "pi", e, replace(u, 0, None))
    assert down(raw(ap(selector(consume=True), second, callback(i), marked), open_env),
                raw(ar(ar(e, use(i, marked)), e), open_env))

    extra = ("d", "u") + open_env
    source = raw(use(i, marked), extra)
    target = raw(ar(test_left("v"), test_right(i, marked)), extra)
    choose, used = infer_control({source: target})
    choose([], old, e)
    assert used == {source}
    variant = pi("v", first, wrapped(i, "v", inside=True))
    assert one_step(raw(variant), raw(new))
    assert head(raw(ap(selector(cast=True), second, callback(i), "v"), open_env)) == (
        "pi", e, replace(u, 0, None))
    inner, inside_used = infer_control({source: target})
    inner([], variant, e)
    assert inside_used == {source}

    check, _ = infer_control({})
    check([("p", E)], family("p"), ar(domain("p"), e))
    for j in [selector(), selector(cast=True), selector(consume=True)]:
        check([], j, B)
    # The smaller C106 instance has one fixed declaration on both sides.
    fn = lam("s", E, ar(e, sample("s")))
    q = pi("j", B, ap("j", E, fn, i))
    good = ap(identity(E), i)
    old_call = lam("d", e, ap("u", selector(cast=True), e))
    new_call = lam("d", e, ap("u", selector(), e))
    assert one_step(raw(old_call, ("u",)), raw(new_call, ("u",)))
    check([("u", q)], old_call, ar(e, sample(good)))
    check([("u", q)], new_call, ar(e, sample(i)))
    check([], new, e)  # the control allows recovery
    for bit in [True, False]:
        t = output(i, bit)
        hidden = ap(lam("p", E, output("p", bit)), i)
        assert weak_step(raw(hidden)) == raw(t)
        assert down(raw(t), raw(old if bit else new))
        assert occurrences(raw(t)[2]) == 1
        check([], hidden, e)
    call = ap(lam("p", E, ap("h", domain("p"), family("p"))), i)
    main = lam("db", e, call)
    context = ("db", "h")
    route = {raw(output(i, True), context): raw(old, context),
             raw(use(i, marked), extra + context):
             raw(ar(test_left("v"), test_right(i, marked)), extra + context)}
    trace, taken = infer_control(route)
    trace([("h", JP)], main, ar(e, old))
    assert taken == set(route)
    check([("h", J)], main, ar(e, output(i, False)))
    return {"written": 1, "in_assignment": 2, "chosen_reductions": len(taken),
            "selector_step": True, "one_assignment_step": True, "both_calls": True, "single_declaration": True}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print(json.dumps(run(), sort_keys=True))
