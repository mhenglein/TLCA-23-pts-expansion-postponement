"""Draft #137, §§120–121. A one-step change in the last product.

Run with python3.12 -B. This checks the syntax, finite positive typings and
the hypotheses of the §117 exclusion. Non-derivability uses that proof.
Never launch a type search on the untypable reduct.
"""
from functools import cache
import json

from paired import (CT, H, HT, J1, app, check, delta, delta1, digest, e,
                    free, lift, loose, node, nodes, size, spine, stages, steps)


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
            "shared_nodes": len(nodes)}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    print(json.dumps(run(), indent=2))
