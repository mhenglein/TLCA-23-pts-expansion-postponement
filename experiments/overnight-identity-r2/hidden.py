"""Draft #137, §§120–121 and 123–124. A one-step change in the last product.

Run with python3.12 -B. This checks the syntax, finite positive typings and
the hypotheses of the §117 exclusion. Non-derivability uses that proof.
Never launch a type search on the untypable reduct.
"""
from functools import cache
import json

from paired import (CT, H, HT, J1, app, check, delta, delta1, digest, e,
                    free, lift, loose, node, nodes, normal, size, spine,
                    stages, steps)


def var(i):
    return node("var", i)


def arrow(t, u):
    return node("pi", t, lift(u))


def arm(t, u):
    # In the extension, the only free use of the new variable is as argument.
    return app(lift(node("lam", t, u)), var(0))


def split_pi(t):
    op, a, b = nodes[t]
    assert op == "pi"
    return a, b


def before(t, k=6):
    a, b = split_pi(t)
    return node("pi", a, arm(a, b) if k == 1 else before(b, k-1))


def field(t, n, k=6):
    if k == 0:
        return steps(t, n)
    a, b = split_pi(t)
    return node("pi", a, field(b, n, k-1))


def data():
    a = before(HT)
    j = stages(0)[1][2]
    raw = J1(delta, delta1, H)
    assert field(raw, 5) == a
    assert field(a, 1) == field(raw, 6) == HT
    return a, j


@cache
def uses(t, i):
    op, a, b = nodes[t]
    if op == "var":
        return int(i == a)
    if op == "sort":
        return 0
    assert op in ("lam", "pi", "app")
    return uses(a, i) + uses(b, i + (op != "app"))


def trail(t, allowed):
    """Recognise P(v) of §117 without reducing its head."""
    n = 0
    while nodes[t][0] == "lam":
        u = nodes[t][2]
        if nodes[u][0] != "lam":
            return False
        # Both operands are arbitrary, even if the head is a wrapper.
        v = nodes[u][2]
        if nodes[v][0] != "app" or nodes[nodes[v][1]][0] != "app":
            return False
        t = nodes[nodes[v][1]][1]
        n += 2
    op, i, _ = nodes[t]
    return op == "var" and i-n in allowed


def marked(t, allowed):
    """Three positions in the final frame under k and the dummy binder."""
    if nodes[t][0] != "pi":
        return False
    op, k, arg = nodes[nodes[t][2]]
    if op != "app" or k != var(0) or nodes[arg][:2] != ("lam", e):
        return False
    f, xs = spine(nodes[arg][2])
    old = {i+2 for i in allowed}
    return len(xs) == 6 and all(trail(z, old) for z in (f, xs[3], xs[5]))


def suitable(t):
    for _ in range(6):
        _, t = split_pi(t)
    return marked(t, {0, 2})


def test_boundary(a, j):
    _, (t, b, first), (_, _, second), _ = stages(1)
    assert j == first
    z = steps(t, 5)
    for ctx in ((CT, a), (CT, HT)):
        assert check(ctx, t) == check(ctx, z) == e
        assert check(ctx, arrow(e, z)) == e
    assert check((CT, a), b) == z
    assert check((CT, HT), b) == steps(z, 1) == second
    assert marked(second, {0, 1}) and not marked(z, {0, 1})


def test_visible(ctx, w, i, j, delay):
    """The old arm can take extra identity steps before its type meets W."""
    for _ in range(delay):
        i = app(node("lam", e, var(0)), i)
    assert steps(i, delay+1) == j
    l = arrow(e, i)
    assert check(ctx, l) == e
    # Extend by v:W, k:L→e, then r:Πz:L.k(λs:e.z e).
    vk = ctx + (w, arrow(lift(l), e))
    assert check(vk[:-1], vk[-1]) == e
    q = app(var(1), node("lam", e, app(var(1), e)))
    rt = node("pi", lift(l, 2), q)
    assert check(vk, rt) == e
    value = app(var(1), node("lam", e, app(var(3), e)))
    assert check(vk+(rt,), app(var(0), var(2))) == value
    # The surviving call alone still has its old exact return.
    assert check(ctx+(w,), app(var(0), e)) == lift(j)


@cache
def redexes(t):
    """Number of occurrences, including annotations and repeated subterms."""
    op, a, b = nodes[t]
    if op in ("sort", "var"):
        return 0
    assert op in ("pi", "lam", "app")
    return int(op == "app" and nodes[a][0] == "lam") + redexes(a) + redexes(b)


def normal_data():
    """§123. Build the two closed subjects with one copy of the changed variable."""
    def family(t, k=6):
        if k == 0:
            return arrow(arrow(e, t), e)
        a, b = split_pi(t)
        return node("pi", a, family(b, k-1))

    c, h = normal(CT), normal(HT)
    a = before(c)
    f, xs = spine(normal(stages(0)[0][1]))
    assert f == var(1) and len(xs) == 6
    # Move the actuals from d,l to d,l,v,k. Only the call head uses v.
    args = tuple(lift(t, 2) for t in xs)
    lam = node("lam", e, lift(app(var(1), *args)))
    b = node("pi", family(c), app(var(0), *args, lam))

    def close(t):
        return node("pi", c, node("pi", h, node("pi", t, b)))
    return c, h, a, b, close(a), close(c)


def test_normal():
    c, h, a, b, left, right = normal_data()
    assert suitable(c) and suitable(h) and not suitable(a)
    assert not any(loose[t] or free[t] for t in (c, h, a, left, right))
    assert check((), left) == check((), c) == check((), h) == check((), a) == e
    assert field(a, 1) == c
    assert redexes(left) == 1 and redexes(right) == 0
    assert normal(left) == right == normal(right)
    g, old = (c, h, c), (c, h, a)
    assert uses(b, 0) == 1 and check(old, b) == e
    k, pair = split_pi(b)
    head, args = spine(pair)
    assert head == var(0) and len(args) == 7 and not loose[k]
    assert all(uses(t, 1) == 0 for t in args[:-1])
    assert nodes[args[-1]][:2] == ("lam", e)
    v, xs = spine(nodes[args[-1]][2])
    assert v == var(2) and tuple(lift(t) for t in args[:-1]) == xs
    assert trail(xs[3], {3}) and trail(xs[5], {4})

    # The changed neutral call still types. Its new assignment is a frame.
    _, actuals = spine(normal(stages(0)[0][1]))
    call = app(var(0), *(lift(t) for t in actuals))
    z, y = check(old, call), check(g, call)
    assert steps(z, 1) == y and marked(y, {1, 2}) and not marked(z, {1, 2})
    assert check(old, z) == check(g, z) == e
    for t in (b, arrow(e, b)):
        w = arm(a, t)
        assert check(old, w) == check(g, w) == e
        assert redexes(w) == 2 and redexes(arm(c, t)) == 1
        assert steps(w, 1) == steps(arm(c, t), 1) == t and redexes(t) == 0
    w = arm(a, arrow(e, b))
    m = node("lam", w, node("lam", e, app(var(1), e)))
    assert uses(m, 0) == 1 and redexes(m) == 2
    assert check(old, m) == node("pi", w, arrow(e, lift(b)))
    return {"redexes": [redexes(t) for t in (left, right, w, m)],
            "terms": {name: [size(t), digest(t).hex()] for name, t in
                      (("closed", right), ("body", b), ("hidden", w), ("single", m))}}


def run():
    a, j = data()
    test_boundary(a, j)
    assert not any(free[t] or loose[t] for t in (CT, HT, a))
    assert not free[j] and loose[j] == 2
    assert check((), CT) == check((), a) == check((), HT) == e
    assert suitable(CT) and suitable(HT) and marked(j, {0, 1})
    assert not suitable(a) and not marked(j, {0}) and not marked(j, {1})

    def close(h):
        return node("pi", CT, node("pi", h, j))
    old, new = close(a), close(HT)
    assert check((), old) == e and old != new
    old_ctx, ctx = (CT, a), (CT, HT)
    i = arm(a, j)
    w = arm(a, arrow(e, j))
    assert steps(i, 1) == j and steps(w, 1) == arrow(e, j)
    for g in (old_ctx, ctx):
        assert check(g, w) == check(g, i) == e
    body = node("lam", e, app(var(1), e))
    m = node("lam", w, body)
    t = node("pi", w, arrow(e, lift(j)))
    assert uses(m, 0) == uses(w, 0) == 1 and uses(body, 1) == 0
    assert check(old_ctx, m) == t and check(old_ctx, t) == e
    # The original unspecialized declaration reduces to a in five steps.
    assert check((CT, J1(delta, delta1, H)), m) == t
    delays = (0, 5, 23)
    for delay in delays:
        test_visible(ctx, w, i, j, delay)
    return {"field_steps": 1, "marked_uses": uses(m, 0), "delays": delays,
            "terms": {name: [size(v), digest(v).hex()] for name, v in
                      (("before", old), ("after", new), ("single", m))},
            "normal": test_normal(), "shared_nodes": len(nodes)}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    print(json.dumps(run(), indent=2))
