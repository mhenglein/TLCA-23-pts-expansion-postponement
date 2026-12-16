"""Draft #137. Finite controls on the families in §§133–134.

Only the ordinary argument quantifies over the depth and all proofs.
Use small depths, no proof search and no inference from failed checking.
"""
from functools import cache
import json

from bare import build, leaves
from hidden import arrow, field, redexes, split_pi, uses, var
from paired import (app, arr, check, e, lam, lift, nfcheck, node, nodes, normal,
                    pi, plug, size, spine, steps, wh)

c, h, a, t, u, plain, arg, w, left, right, _, _ = build()
_, d = split_pi(plain)
d, _ = split_pi(d)
z = node("pi", t, node("pi", d, arr(arr(e, e), e)))
first = lam(e, lambda x: arr(e, x))
second = lam(e, lambda x: arr(arr(e, x), e))


def abstract_pair(b):
    return node("lam", t, node("lam", d, b))


def body(term):
    _, x, y = nodes[term]
    assert x == t and nodes[y][:2] == ("lam", d)
    return nodes[y][2]


@cache
def layer(n):
    """Return λf.λy.E_n(f,y) in literal normal syntax."""
    if n == 0:
        dt, b = split_pi(body(left))
        assert dt == e and lift(plug(b, e)) == b
        return abstract_pair(plug(b, e))
    return push(layer(n-1))


def push(term):
    """Add one layer. The input type may also be the identity-test family."""
    _, sort_t, inner = nodes[term]
    _, domain, prev = nodes[inner]
    assert sort_t == t

    def pair(b):
        return node("lam", t, node("lam", domain, b))

    test = node("pi", t, node("pi", domain, arr(arr(e, e), e)))
    pack = pair(node("lam", arr(e, e), app(var(0), lift(prev))))
    assert nfcheck((), pack) == test
    p = arrow(lift(domain), arr(test, e))
    j = node("pi", p, app(var(0), var(1), pack))

    def choose(delta):
        return node("lam", lift(domain),
                    node("lam", test, app(var(0), var(3), var(1), delta)))

    ask = app(var(1), lift(choose(first), 2), e)
    return pair(node("pi", j, app(var(0), lift(choose(second)),
                                 node("lam", e, ask))))


@cache
def actual(n):
    return steps(app(layer(n), u, var(0)), 2)


def inspect(n, m):
    assert check((a,), m) == e and uses(m, 0) == 1
    if n == 0:
        _, m1 = split_pi(m)
        _, m2 = split_pi(m1)
        _, pair = split_pi(m2)
        op, args = spine(nodes[nodes[pair][2]][2])
        assert op == var(4) and len(args) == 6
        return
    store, conclusion = split_pi(m)
    p, use = split_pi(store)
    f, xs = spine(use)
    assert f == var(0) and len(xs) == 2 and xs[0] == var(1)
    assert check((c,), store) == e
    assert check((c, p), app(f, xs[0])) == arr(z, e)
    assert uses(conclusion, 1) == 0
    ctx = (a, store)
    for call, env, depth, delta in [
        (nodes[conclusion][1], ctx, 1, second),
        (nodes[nodes[nodes[conclusion][2]][2]][1], ctx+(e,), 2, first),
    ]:
        op, args = spine(call)
        assert op == var(depth-1) and len(args) == 1
        assignment = app(args[0], var(depth), xs[1])
        assert check(env, call) == assignment
        tail = lift(actual(n-1), depth)
        assert steps(assignment, 5) == app(delta, tail)
        assert steps(assignment, 6) == wh(assignment) == plug(nodes[delta][2], tail)


def mix(m, i, j, k):
    """Independently contract each of the three D(u) occurrences."""
    store, conclusion = split_pi(m)
    p, use = split_pi(store)
    xd, result = split_pi(p)
    mixed = node("pi", node("pi", field(xd, i), result), use)

    def change(call, count):
        f, (selector,) = spine(call)
        op, q, b = nodes[selector]
        assert op == "lam" and q == xd
        return app(f, node(op, field(q, count), b))

    _, call, arg = nodes[conclusion]
    _, _, request = nodes[arg]
    changed = app(change(nodes[request][1], k), e)
    return node("pi", mixed, app(change(call, j), node("lam", e, changed)))


def stop_early():
    """Bad variant. D_j appears before the return F u v is exposed."""
    store = node("pi", arg, app(var(0), var(1), layer(0)))
    inner = app(var(0), u, var(1))
    yes = node("lam", c, node("lam", plain, arrow(e, inner)))
    no = node("lam", c, node("lam", plain, arrow(arrow(e, inner), e)))
    call = app(var(1), yes, e)
    m = node("pi", store, app(var(0), no, node("lam", e, call)))
    result = app(layer(0), u, var(2))
    assert check((c, store, e), call) == result
    assert check((c, store, e), result) == e
    assert check((c,), m) == e and redexes(m) == 0 and uses(m, 0) == 1
    assert steps(result, 2) == lift(actual(0), 2)


def run():
    stop_early()
    out = []
    for n in range(6):
        term, raw = layer(n), actual(n)
        assert nfcheck((), term) == plain and redexes(term) == 0
        m = normal(raw)
        assert redexes(m) == 0 and redexes(node("pi", a, m)) == 1
        for variant in (raw, m):
            inspect(n, variant)
        for reduced in (False, True):
            k, stores = leaves((a,), m, 0, reduced)
            assert k == n+1 and len(stores) == n
            for depth, term in enumerate(stores, 1):
                expected = lift(actual(n-depth), 2*depth)
                assert term == (normal(expected) if reduced else expected)
        if n:
            assert mix(raw, 6, 6, 6) == m and mix(raw, 0, 0, 0) == raw
            # All seven positions on each arm at depth one, then one
            # asymmetric check at each further depth.
            for i in (range(7) if n == 1 else (n,)):
                sample = mix(raw, i, 6-i, 2*i % 7)
                assert normal(sample) == m
                inspect(n, sample)
        out.append([n, size(m), k])
    # Level zero specializes K. Further levels specialize three D fields.
    increments = {size(layer(n))-size(layer(n-1)) for n in range(1, len(out))}
    assert len(increments) == 1
    assert {b[1]-a0[1] for a0, b in zip(out[1:], out[2:])} == increments
    return out


def terminal(b, it):
    """Compare the two literal calls. Only the requested type is changed."""
    from hidden import marked

    def candidate(x, delayed):
        query = app(var(0), x, b.a)
        m = steps(app(b.pack, u, query), 2)
        ctx = (it,)
        for _ in range(4):
            domain, m = split_pi(m)
            ctx += (domain,)
        _, _, intro = nodes[m]
        call = nodes[intro][2]
        hd, args = spine(call)
        assert hd == var(5) and len(args) == 9 and args[:3] == (x, b.a, var(2))
        top = app(u, *args[-6:])
        target = steps(top, 6)
        assert redexes(top) == 1 and marked(target, {3, 4})
        assert check(ctx+(e,), top) == e
        assignment = check(ctx+(e,), call)
        assert assignment == (top if delayed else target)
        return top, target

    assert candidate(b.x, True) == candidate(b.y, False)


def fixed(bound):
    """Single-use functions at the fixed identity. Only positive R calls."""
    from fast import interface, path, select, three
    b = three()
    it, _ = interface()
    terminal(b, it)
    example = b.pack
    test = nfcheck((), example)
    _, dy = split_pi(test)
    dy, _ = split_pi(dy)
    assert b.u == u and plug(dy, u) == b.x and normal(b.x) == b.y
    assert nfcheck((), b.a) == b.y

    def pick(j):
        def at(r):
            def pack(f):
                d0 = plug(dy, f)
                def cont(z0):
                    return select(steps(app(example, f, z0), 2), j)
                return lam(d0, lambda y: app(r, d0, y, lam(d0, cont)))
            return pi(arr(test, e), lambda s: app(s, lam(t, pack)))
        return lam(b.base, at)

    decl = nodes[nodes[b.g][2]][1]
    query = app(var(0), b.x, b.a)
    assert check((it,), app(var(0), b.x)) == arr(b.x, b.x)
    assert check((it,), query) == b.x
    assert normal(arr(b.x, b.x)) == arr(b.y, b.y)
    stages = []
    seen = []
    for depth in range(bound+1):
        assert nfcheck((), example) == test and redexes(example) == 0
        first0, second0 = pick(1), pick(2)
        assert nfcheck((), first0) == nfcheck((), second0) == arr(b.base, e)
        ask = app(var(1), first0, b.w, e)
        inside = app(var(0), second0, b.w, node("lam", e, ask))
        m = node("pi", decl, inside)
        g = node("lam", it, m)
        if depth == 0:
            assert g == b.g
        terms = path(g, 3)
        endpoint, _ = split_pi(terms[-1])
        failed = steps(app(example, u, b.a), 2)
        assert check((endpoint, e), ask) == failed
        raw = steps(app(example, u, query), 2)
        assert check((it,), raw) == e
        assert check((it, decl, e), ask) == lift(raw, 2)
        if depth:
            # The direct operand can be assigned Y both ways. In one
            # variant the syntax keeps the larger X for the next call.
            store, _ = split_pi(raw)
            operator, uses0 = split_pi(store)
            src, arguments = spine(uses0)
            assert src == var(0) and arguments[0] == lift(query)
            assert split_pi(operator)[0] == b.x
            short = app(var(1), b.y, b.a)
            assert check((it, operator), short) == b.y
            assert check((it, operator), app(src, short)) == split_pi(operator)[1]
            assert normal(arguments[0]) == short
        count, stored = leaves((it,), m, 0, False)
        assert count == depth+2 and len(stored) == depth+1
        assert all(redexes(x) > 0 for x in stored)
        seen.append(raw)
        assert stored == tuple(lift(row, 2*k) for k, row in
                               enumerate(reversed(seen), 1))
        stages.append([depth, size(g), count])
        if depth != bound:
            example = push(example)
    return stages


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    print(json.dumps({"bare": run(), "fixed": fixed(5), "nodes": len(nodes)}))
