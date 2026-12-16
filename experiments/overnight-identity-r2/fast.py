"""Draft #137. Finite checks for the three-step test and its five-step control.

The check() and nfcheck() calls only witness positive judgments. The negative
and universal assertions need the proofs in the note or the stdin test.
"""
from functools import cache
import json
from typing import NamedTuple

from hidden import arrow, marked, redexes, split_pi, suitable, uses, var
from paired import (C, CT, H, HT, J, J1, app, arr, cbody, check, ct, delta,
                    delta1, digest, e, free, lam, lift, loose, nfcheck, node,
                    nodes, normal, pi, plug, size, spine, stages, step, steps, wh)


class Witness(NamedTuple):
    x: int
    y: int
    a: int
    b: int
    left: int
    right: int
    w: int
    pack: int
    u: int
    aux: int
    identity: int
    base: int
    fresh: int
    plain: int
    g: int


def interface():
    it = pi(e, lambda x: arr(x, x))
    ident = lam(e, lambda x: lam(x, lambda y: y))
    return it, ident


@cache
def three():
    it, ident = interface()
    base = pi(e, lambda x: arr(x, arr(arr(x, e), e)))
    c, h = normal(CT), normal(HT)
    domain = normal(ct(pi, lambda *_: e))
    u = normal(C)
    a = lam(c, lambda x: x)

    def family(f):
        return arr(c, ct(pi, lambda *args: app(f, *args)))

    def handler(f):
        return ct(pi, lambda *args: arr(arr(e, app(f, *args)), e))

    def test(f, y):
        def end(d, l, v):
            args = delta, delta1, H, l, step(C), step(d)
            return pi(handler(f), lambda k:
                      app(k, *args, lam(e, lambda _: app(y, v, *args))))
        return pi(c, lambda d: pi(h, lambda l: pi(c, lambda v: end(d, l, v))))

    ktype = normal(pi(domain, lambda f: arr(family(f), e)))
    w = lam(ktype, lambda k: app(k, u, a))

    def choose(j):
        def cont(r):
            def last(f):
                fun = lam(family(f), lambda z: select(test(f, z), j))
                return lam(family(f), lambda y: app(r, family(f), y, fun))
            return pi(arr(ktype, e), lambda s: app(s, lam(domain, last)))
        return normal(lam(base, cont))
    left, right = choose(1), choose(2)

    def rho(p):
        return lam(e, lambda x: lam(x, lambda y:
                   lam(arr(x, e), lambda f: app(f, app(p, x, y)))))

    def declaration(p):
        return pi(arr(base, e), lambda k: app(k, rho(p)))

    def result(s):
        return app(s, right, w, lam(e, lambda _: app(s, left, w, e)))

    g = lam(it, lambda p: pi(declaration(p), result))
    pack = normal(lam(domain, lambda f: lam(family(f), lambda y: test(f, y))))
    body = plug(nodes[pack][2], u)
    tag, x, b = nodes[body]
    assert tag == "lam"
    y = arr(c, c)
    aux = lam(it, lambda p: app(p, ktype, pack, u, a))
    fresh = node("pi", arr(base, e), app(var(0), var(1)))
    plain = lam(e, lambda x: lam(x, lambda y: lam(arr(x, e), lambda f: app(f, y))))
    return Witness(x, y, a, b, left, right, w, pack, u, aux, ident, base, fresh, plain, g)


def select(t, j):
    return arrow(e, t) if j == 1 else arrow(arrow(e, t), e)


@cache
def contract(t):
    """Contract the unique occurrence, whatever its depth or binder."""
    assert redexes(t) == 1
    k, a, b = nodes[t]
    if k == "app" and nodes[a][0] == "lam":
        return plug(nodes[a][2], b)
    if redexes(a):
        return node(k, contract(a), b)
    return node(k, a, contract(b))


def path(g, count):
    it, ident = interface()
    assert not loose[g] and not free[g] and normal(g) == g
    assert check((), g) == arr(it, e) and uses(nodes[g][2], 0) == 1
    terms = [app(g, ident)]
    for _ in range(count):
        assert check((), terms[-1]) == e
        terms.append(contract(terms[-1]))
    assert redexes(terms[-1]) == 0 and normal(terms[0]) == terms[-1]
    return terms


def test_three():
    x, y, a, b, left, right, w, pack, u, aux, ident, base, fresh, plain, g = three()
    it, _ = interface()
    lost = plug(b, a)
    assert nfcheck((), aux) == arr(it, e)
    assert steps(app(aux, ident), 5) == wh(app(aux, ident)) == lost
    assert normal(x) == y and x != y
    assert nfcheck((), a) == y and nfcheck((), y) == e
    assert check((), x) == check((x,), b) == e
    k = nfcheck((), pack)
    assert nfcheck((), u) == split_pi(k)[0]
    assert nfcheck((), w) == arr(k, e)
    terms = path(g, 3)
    target, _ = split_pi(terms[-1])
    assert target == pi(arr(base, e), lambda z: app(z, plain))
    for j, selector in enumerate((left, right), start=1):
        assert nfcheck((), selector) == arr(base, e)
        f = nfcheck((base, fresh), app(var(0), selector))
        _, d = split_pi(f)
        assert f == wh(app(selector, var(1)))
        # Stop at the neutral head. Do not normalize the domain x.
        assert wh(plug(d, w)) == app(var(1), x, a, node("lam", x, select(b, j)))
        _, z = split_pi(wh(app(selector, plain)))
        assert wh(plug(z, w)) == select(lost, j)
    assert check((target,), app(var(0), left, w, e)) == lost

    c, h = normal(CT), normal(HT)
    assert suitable(c) and suitable(h)
    t = lost
    for ty in (c, h, c):
        dom, t = split_pi(t)
        assert dom == ty
    _, pair = split_pi(t)
    op, k, arg = nodes[pair]
    assert op == "app" and spine(k)[0] == var(0) and nodes[arg][:2] == ("lam", e)
    f, args = spine(nodes[arg][2])
    assert f == a and args[0] == var(2) and len(args) == 7
    _, raw = spine(normal(stages(0)[0][1]))
    assert args[1:] == tuple(lift(z, 3) for z in raw)
    assert spine(k)[1] == tuple(lift(z, 2) for z in raw)
    assert marked(check((c, h, c), app(var(0), *(lift(z) for z in raw))), {1, 2})
    return terms


def test_five():
    """The alternative normal assignment proof reaches a normal loss at five."""
    it, _ = interface()
    ret = lam(e, lambda t: t)
    elim = lam(e, lambda t: arr(arr(e, t), e))

    def field(i):
        def change(k):
            def delayed(p, q, h, l, v, w):
                ty = pi(J(p, q), lambda b: arr(J1(p, q, b), e))
                f = lam(J(p, q), lambda b:
                        lam(J1(p, q, b), lambda d: cbody(p, q, b, d, v, w)))
                return app(k, app(i, ty, f, h, l))
            return ct(pi, delayed)
        return pi(arr(e, e), change)

    def nested(i):
        def body(d, l):
            xs = delta, delta1, H, l, step(C), step(d)
            return pi(field(i), lambda v:
                      app(v, elim, *xs, lam(e, lambda _: app(v, ret, *xs))))
        return pi(CT, lambda d: pi(HT, lambda l: body(d, l)))

    g = normal(lam(it, nested))
    assert nfcheck((), g) == arr(it, e)
    terms = path(g, 5)
    after = normal(pi(arr(e, e), lambda k: ct(pi, lambda *zs: app(k, cbody(*zs)))))
    c, rem = split_pi(terms[-1])
    h, rem = split_pi(rem)
    post, b = split_pi(rem)
    assert (c, h, post) == (normal(CT), normal(HT), after)
    v, xs = spine(b)
    assert v == var(0) and xs[0] == elim and len(xs) == 8
    assert nodes[xs[-1]][:2] == ("lam", e)
    v, ys = spine(nodes[xs[-1]][2])
    _, raw = spine(normal(stages(0)[0][1]))
    assert v == var(1) and ys[0] == ret
    assert ys[1:] == tuple(lift(t) for t in xs[1:7])
    assert xs[1:7] == tuple(lift(t) for t in raw)
    for n, t in enumerate(terms[1:], start=1):
        ctx = ()
        for _ in range(3):
            dom, t = split_pi(t)
            ctx += (dom,)
        tag = check(ctx, app(var(0), *xs[:-1]))
        op, identity, z = nodes[check(ctx, app(var(0), ret, *xs[1:7]))]
        assert (op, identity) == ("app", ret)
        assert tag == app(elim, z)
        if n == 5:
            assert marked(z, {1, 2})
        else:
            assert check(ctx, z) == e
    return terms


def report(terms):
    return {"redexes": [redexes(t) for t in terms],
            "sizes": [size(t) for t in terms],
            "endpoint": digest(terms[-1]).hex()}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    print(json.dumps({"three": report(test_three()), "five": report(test_five()),
                      "shared_nodes": len(nodes)}, indent=2))
