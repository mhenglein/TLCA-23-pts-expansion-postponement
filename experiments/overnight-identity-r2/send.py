"""Exact head delivery for two §27 fixtures. No search or typing oracle."""
import json

from arguments import RU, identity, normal
from boundary import steps
from check import P, S, ap, ar, lam, pi, raw, replace
from receiver import cell
from returns import bind, make_checker, redexes, under, weak_step


def send(t, value):
    return pi("R", ar(t, S),
              pi("k", pi("u", t, ap("R", "u")), ap("R", value)))


def give(t, value):
    return lam("R", ar(t, S),
               lam("k", pi("u", t, ap("R", "u")), ap("k", value)))


def expose(t, wanted):
    """Stop at the first product. No conversion test here."""
    for n in range(65):
        step = weak_step(t)
        if step is None:
            assert t[0] == "pi" and t == wanted
            return n
        t = step
    raise RuntimeError("head bound inconclusive")


def staged(sort):
    # x : f e. Its value f e has type e while f is still a variable.
    t = ar(S, S)
    i = identity(S)
    a = ap(i, S)
    fx = ap("f", S)
    m = cell(fx, "x")
    original = cell(a, a)
    code = give(t, i)
    z = send(t, i)
    tree = make_checker(other_output=raw(original) if sort == P else None)
    base = under([], tree)
    base(code, z)
    base(original, sort)
    assert not redexes(raw(code)) and not redexes(raw(z))
    under([("f", t)], tree)(fx, S)
    assert normal(raw(fx, ("f",))) != normal(S) and normal(raw(a)) == S
    under([("f", t), ("x", fx)], tree)(give(S, m), send(S, m))

    # c sends i. Compute a second sender without writing a redex in its body.
    ca = ap("c", lam("f", t, send(S, fx)), lam("f", t, give(S, fx)))
    # Deliver (lambda x:f e. lambda d:e. give e m) with i in place of f.
    family = pi("x", fx, ar(S, send(S, m)))
    part = ap("c", lam("f", t, ar(S, family)),
              lam("f", t, lam("d0", S, lam("x", fx, lam("d", S, give(S, m))))), S)
    # Only the family in the type comparison uses the contraction i e -> e.
    call = ap(ca, lam("x", S, ar(S, send(S, cell(S, "x")))), part, S)
    w = ap(call, lam("u", S, S), lam("u", S, ar(S, "u")))
    # Lower the last assignment (lambda u:e.e) m to e for formation.
    assert weak_step(tree((raw(z),), raw(w, ("c",)))[0]) == S
    assert not redexes(raw(w, ("c",)))
    instance = replace(raw(w, ("c",)), 0, raw(code))
    result = raw(ar(S, original))
    count = expose(instance, result)
    spine = pi("c", z, w)
    base(z, S)
    assert (S, S, S) in RU  # the two sortings above form the spine type
    assert not redexes(raw(spine))
    assert tree((raw(spine),), raw(ap("g", code, S), ("g",)))[0] == raw(original)

    # Passing an administrative identity inside the data changes the first
    # product, even though one more contraction would reach the right result.
    different = ap(call, lam("u", S, S), lam("u", S, ar(S, ap("z", "u"))))
    alt = bind(lam, [("c", z), ("z", t)], different)
    assert not redexes(raw(alt))
    assert normal(tree((), raw(alt))[0]) == raw(ar(z, ar(t, S)))
    extra = raw(ar(S, ap(i, original)))
    assert weak_step(extra[2]) == result[2]
    assert extra != result and normal(extra) == normal(result)
    assert weak_step(extra) is None
    expose(raw(ap(alt, code, i)), extra)
    return count


def nonnormal_type():
    # An open normal payload whose inferred assignment is a redex.
    t = ar(S, S)
    i = identity(S)
    a = ap(i, S)
    d = pi("F", t, ap("F", S))
    m = ap("y", i)
    b = ap("p", S)
    params = [("p", t), ("y", d), ("u", b)]
    selector = bind(lam, params, give(b, "u"))
    typ = bind(pi, params, send(b, "u"))
    leaf = lam("j", typ, ap("j", i, "y", m))
    tree = make_checker()
    base = under([], tree)
    base(selector, typ)
    local = under([("y", d)], tree)
    local(m, a)
    local(leaf, ar(typ, send(a, m)))
    assert redexes(raw(a)) and not redexes(raw(m, ("y",)))
    assert not any(redexes(raw(u, ("y",))) for u in (selector, leaf, typ))
    # The open call exposes the original m in a sorted-assignment test.
    k = lam("x", S, ar(S, cell(S, "x")))
    applied = ap(leaf, selector, lam("x", S, S), k)
    assert weak_step(tree((raw(d),), raw(applied, ("y",)))[0]) == S
    want = raw(ar(S, cell(S, m)), ("y",))
    return expose(raw(applied, ("y",)), want)


def boundary():
    # The redex initially has a closed function. The inner step captures a
    # surviving binder in the function of a redex. Check its de Bruijn index.
    fun = lam("u", S, lam("v", S, "u"))
    whole = lam("x", S, ap(fun, "x", S))
    later = lam("x", S, ap(lam("v", S, "x"), S))
    tree = under([], make_checker())
    tree(whole, ar(S, S))
    tree(later, ar(S, S))
    assert weak_step(raw(whole)) is None
    assert weak_step(raw(whole)[2]) == raw(later)[2]
    assert raw(later)[2][1][2] == 1
    assert weak_step(raw(later)[2]) == 0


def proxies():
    # X : e, y : i X, F : X -> i X. The new spines use bare earlier
    # heads in their prefixes. A bound lambda tests reflection of its store.
    i = identity(S)
    x = ap("g", S)
    y = ap("h", "g", S)
    f = ap("j", "g", "h", S)
    old = [("X", S), ("y", ap(i, "X")), ("F", ar("X", ap(i, "X")))]
    new = [("g", ar(S, S))]
    new += [("h", bind(pi, new, ar(S, x)))]
    new += [("j", bind(pi, new, ar(S, ar(x, x))))]
    tree = make_checker()
    before = under(old, tree)
    after = under(new, tree)
    after(x, S)
    after(y, x)
    after(f, ar(x, x))
    assert not any(redexes(raw(a, ("h", "g"))) for _, a in new)
    before(cell("X", ap("F", "y")), S)
    after(cell(x, ap(f, y)), S)

    def terms(v, a, b):
        call = ap(lam("t", v, ap(b, "t")), a)
        return cell(v, call), cell(v, ap(b, a))

    for ds, data in ((old, ("X", "y", "F")), (new, (x, y, f))):
        env = tuple(k for k, _ in reversed(ds))
        top, bottom = terms(*data)
        under(ds, tree)(top, S)
        assert steps(raw(top, env)) == {raw(bottom, env)}
        assert not redexes(raw(bottom, env))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    boundary()
    proxies()
    print(json.dumps({"two_outputs": [staged(k) for k in (S, P)],
                      "open_steps": nonnormal_type(), "same_normal_different_head": True,
                      "under_binder": True, "proxies": 3}, sort_keys=True))
