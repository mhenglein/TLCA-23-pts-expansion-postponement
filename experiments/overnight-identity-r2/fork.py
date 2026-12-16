"""§§39-40. A positive control only. No assumption of an EP failure."""
import json
from functools import cache

from arguments import extend, identity, normal
from check import S as e, ap, ar, head, lam, pi, raw, replace
from fixed import down
from returns import A as i, D as E, D0 as L, J, weak_step

JP = E[3]
KAPPA = lam("_kappa", e, e)
TAKE = [lam("left", e, lam("right", e, name)) for name in ("left", "right")]


def sample(t):
    # C106-style control at E and L, using both endings' common R part.
    f = lam("z0", e, ar(e, "z0"))
    inner = lam("d0", e, ap(t, "s0", e, f, e, e))
    return pi("s0", J, pi("k0", ar(ar(e, e), e), ap("k0", inner)))


def cell(b, o):
    # b = None means the contracted form. Inner names stay distinct.
    typ = ar(ap("qg", o), L)
    c = "zg" if b is None else ap(identity(ar(ap("qg", b), E)), "zg")
    return pi("qg", ar(e, e), pi("fg", ar(typ, e), pi("zg", typ, ap("fg", c))))


def pair(left, right):
    return pi("sel", ar(e, ar(e, e)), ap("sel", left, right))


def read(v, j):
    r = ar(e, E)
    goal = sample(ap(identity(r), "y", e))
    f = lam("z", r, ar(e, sample(ap("z", e))))
    n = ap(v, TAKE[j], KAPPA, f, "y", e)
    return pi("y", ar(e, L), pi("k", ar(ar(e, goal), e),
                                  ap("k", lam("d", e, n))))


def first(p, side):
    o = ap(lam("r", E, sample("r")), p)
    good = cell(o, o)
    late = cell(None, o)
    return {"K": pair(cell(sample(p), o), good), "W": pair(good, good),
            "V": pair(good, late), "K-": pair(late, good)}[side]


def second(p, x, keep=(True, True)):
    def entry(j):
        o = ap(lam("t", first(p, "W"), read("t", j)), x)
        return cell(read(x, j) if keep[j] else None, o)

    return pair(entry(0), entry(1))


def argument(p):
    return ap(lam("x", first(p, "K"), second(p, "x")), ap("u", p))


def family(p):
    return lam("w", argument(p), ar(read("w", 0), read("w", 1)))


def output(p, cast):
    a = argument(p)
    w = ap(identity(a), "w") if cast else "w"
    return pi("w", a, ap(family(p), w))


def fork(p):
    v = ap("u", p)
    a = second(p, v, (True, False))
    b = ap(lam("x", first(p, "K-"), second(p, "x", (False, True))), v)
    out = pi("w", a, ar(read("w", 0), read(ap(identity(b), "w"), 1)))
    return a, b, out


U = pi("p", L, first("p", "V"))
CALL = ap(lam("p", E, ap("h", argument("p"), family("p"))), i)
TERM = lam("u", U, lam("unused", e, CALL))


def infer_control(choices):
    # In the 0:0, 000 fragment. Use beta joins only at application.
    used = set()

    @cache
    def infer(g, t):
        if isinstance(t, int):
            assert 0 <= t < len(g)
            return g[t]
        if t == e:
            return e
        tag, a, b = t
        x = infer(g, a)
        if tag == "app":
            p = head(x)
            assert p[0] == "pi"
            y = infer(g, b)
            assert normal(p[1]) == normal(y)
            return replace(p[2], 0, b)
        assert x == e
        gg = extend(g, a)
        y = infer(gg, b)
        if tag == "pi":
            assert y == e
            return e
        assert tag == "lam"
        if y in choices:
            u = choices[y]
            assert down(y, u)
            used.add(y)
            y = u
        assert infer(gg, y) == e
        return "pi", a, y

    def test(ds, term, expected):
        names, g = (), ()
        for name, decl in ds:
            t = raw(decl, names)
            assert infer(g, t) == e
            g = extend(g, t)
            names = (name,) + names
        assert infer(g, raw(term, names)) == raw(expected, names)

    return test, used


def run():
    a, b, cut = fork(i)
    actual = argument(i)
    env = ("u",)
    t, f = [raw(output(i, bit), env) for bit in (True, False)]
    trigger = raw(actual, env)
    for g in (a, b):
        assert down(trigger, raw(g, env))
    assert down(t, raw(cut, env))
    assert normal(t) == normal(f)
    for bit, end in [(True, t), (False, f)]:
        hidden = ap(lam("p", E, output("p", bit)), i)
        assert weak_step(raw(hidden, env)) == end
    here = [("u", U)]
    test, _ = infer_control({})
    test([], i, L)
    test([], U, e)
    for typ in (a, b, cut):
        test(here, typ, e)
    for cast in (True, False):
        hidden = ap(lam("p", E, output("p", cast)), i)
        test(here, hidden, e)
        test(here, output(i, cast), e)
    # At the old return choose two different reducts for the same domain.
    # The new side also succeeds in this positive control.
    for h, bit in [(JP, True), (J, False)]:
        test([("h", h)] + here, CALL, output(i, bit))
        test([("h", h)], TERM, pi("u", U, ar(e, output(i, bit))))
    bound = ("unused", "u", "h")
    source = raw(output(i, True), bound)
    target = raw(cut, bound)
    choose, used = infer_control({source: target})
    choose([("h", JP)], TERM, pi("u", U, ar(e, cut)))
    assert used == {source}
    return {"both_head_paths": True, "two_distinct_domain_choices": a != b,
            "both_controls_have_R_types": True, "old_split_checked": bool(used)}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print(json.dumps(run(), sort_keys=True))
