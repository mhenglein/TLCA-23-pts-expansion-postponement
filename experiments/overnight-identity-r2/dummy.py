"""A trailing unused parameter. Typed finite controls and raw residual checks."""
import json
from functools import cache

from anchors import all_reducts
from arguments import identity
from boundary import steps
from check import P, S, ap, ar, lam, lift, pi, raw, replace, tower, uses
from returns import A, D, D0, J, make_checker, under, weak_step

X = "_anchor"
I = identity(X)
T = ar(X, X)


@cache
def mark(t):
    # All inputs use fresh names for X and _extra.
    if not isinstance(t, tuple):
        assert t not in (X, "_extra")
        return t
    if t[0] == "app":
        return ap(mark(t[1]), mark(t[2]), I)
    k, v, a, b = t
    assert v not in (X, "_extra")
    return k, v, mark(a), (k, "_extra", T, mark(b))


def drop(body):
    a = replace(body, 0, S)
    assert lift(a) == body
    return a


@cache
def read(t, x):
    """Read residual forms only. Return erasure and the finished translation."""
    if not isinstance(t, tuple):
        assert t != x or x == S
        return t, t
    domain = ("pi", x, lift(x))
    k, a, b = t
    if k != "app":
        assert b[:2] == (k, lift(domain))
        av, aa = read(a, x)
        bv, bb = read(drop(b[2]), lift(x))
        return (k, av, bv), (k, aa, (k, lift(domain), lift(bb)))
    assert b == ("lam", x, 0)
    if a[0] == "lam":
        assert a[1] == domain
        return read(drop(a[2]), x)
    assert a[0] == "app"
    f, ff = read(a[1], x)
    u, uu = read(a[2], x)
    return ap(f, u), ap(ff, uu, b)


@cache
def annotations(t, x, inside=False):
    """Each occurrence of the anchor lies in a binder domain."""
    if not isinstance(t, tuple):
        return x != t or inside
    k, a, b = t
    if k == "app":
        if isinstance(a, tuple) and a[0] == "lam":
            assert uses(a, {x})
        return annotations(a, x, inside) and annotations(b, x, inside)
    return annotations(a, x, True) and annotations(b, x + 1, inside)


def residuals(old, arg):
    marked = raw(mark(old), (X,))
    if arg == S:
        marked = replace(marked, 0, S)
    else:
        assert arg == 0
    assert read(marked, arg) == (raw(old), marked)
    source = all_reducts(raw(old))
    states = all_reducts(marked)
    active = silent = 0
    for u in states:
        v, w = read(u, arg)
        assert v in source and w in all_reducts(u)
        assert read(w, arg) == (v, w)
        if arg == 0:
            assert annotations(u, 0)
        for uu in steps(u):
            vv = read(uu, arg)[0]
            if vv == v:
                silent += 1
            else:
                active += 1
                assert vv in steps(v)
    assert {read(u, arg)[0] for u in states} == source
    return len(states), active, silent


def fixture():
    def b(h):
        return pi("s", J, pi("k", ar(J, S), ap("k", ap(h, "s"))))

    tree = make_checker()
    under([("h", D)], tree)(b("h"), S)
    dom, a, body = mark(D), mark(A), mark(b("h"))
    stages = all_reducts(raw(dom, (X,)))
    assert len(stages) == 3 and raw(mark(D0), (X,)) in stages
    assert all(len(steps(t)) <= 1 and tree((S,), t)[0] == S for t in stages)
    assert not steps(raw(a, (X,)))
    old_body = replace(lift(raw(body, ("h", X))), 1,
                       raw(ap(identity(dom), "h"), ("h", X)))
    old_call = ap(("lam", raw(dom, (X,)), ("pi", S, lift(old_body))), raw(a, (X,)))
    new_call = raw(ap(lam("h", dom, ar(S, body)), a), (X,))
    old = ("pi", S, old_call)
    new = ("pi", S, new_call)
    assert new in steps(old)
    m = replace(old_body, 0, raw(a, (X,)))
    n = raw(mark(b(A)), (X,))
    assert n in steps(m)
    assert weak_step(old_call) == ("pi", S, lift(m))
    assert weak_step(new_call) == ("pi", S, lift(n))
    assert tree((), old)[0] == tree((), new)[0] == S
    assert all(annotations(t[2], 0) for t in all_reducts(old))

    for d, u in ((old, m), (new, n)):
        # Read two independent forms, one supplies the fresh variable,
        # one supplies the literal sort. The small input is positive on both.
        sy = raw(lam(X, S, ap("g", X, S)), ("g",))
        literal = raw(lam("d", S, ap("g", S, S)), ("g",))
        assert tree((d,), sy)[0] == ("pi", S, u)
        assert tree((d,), literal)[0] == ("pi", S, lift(replace(u, 0, S)))
    first = residuals(b(A), 0)
    assert first == residuals(b(A), S)
    return len(all_reducts(old)), first


def sort_control():
    # Exhaust all sort outputs on a product-only term. 0 and 1 have just
    # their self axioms. 2 is fresh. There is no product on (1,1).
    fresh = "2"
    rules = {(S, S, S), (S, S, P), (S, P, S), (P, S, S)}
    good = rules | {(fresh, s, s) for s in (S, P, fresh)} | {(S, fresh, S)}
    bad = good | {(fresh, P, S)}

    def outputs(t, table):
        if not isinstance(t, tuple):
            assert t in (S, P, fresh)
            return {t}
        assert t[0] == "pi"
        dom, cod = outputs(t[2], table), outputs(t[3], table)
        return {o for p, q, o in table if p in dom and q in cod}

    def image(orig, anchor):
        return ar(orig[2], ar(ar(anchor, anchor), orig[3]))

    for left in (S, P):
        for right in (S, P):
            m = ar(left, right)
            assert outputs(m, rules) == outputs(image(m, fresh), good)
    m = ar(P, P)
    assert not outputs(m, rules)
    assert outputs(image(m, S), rules) == {S}
    assert outputs(image(m, fresh), bad) == {S}
    assert outputs(ar(S, S), rules) == {S, P}


def run():
    sort_control()
    data = fixture()
    target = ap(lam("u", S, ar("u", "u")), ap(identity(S), S))
    graph = residuals(target, 0)
    assert graph == residuals(target, S)
    # Exactly the initial head path to the identity frame. No normalization.
    t = tower("identity")
    v = raw(t)
    w = raw(mark(t), (X,))
    count = 0
    while v[0] == "app":
        assert count < 20
        v = weak_step(v)
        w = weak_step(weak_step(w))
        assert v is not None and w is not None
        assert read(w, 0) == (v, w)
        count += 1
    assert v[0] == "pi" and annotations(w, 0)
    print(json.dumps({"declaration_states": data[0], "return_graph": data[1],
                      "copy_graph": graph, "source_head": count,
                      "translated_head": 2*count, "table_control": True},
                     sort_keys=True))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    run()
