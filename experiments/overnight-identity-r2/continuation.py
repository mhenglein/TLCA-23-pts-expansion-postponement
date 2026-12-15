"""§82. Three first returns using the C018 indices. Positive R proofs only."""
from functools import cache
import json

from arguments import extend, normal
from check import S as e, ap, ar, head, lam, pi, raw, replace
from predicate import pack
from returns import bind, weak_step


def pred(a):
    return ar(a, e)


def pp(a):
    return pred(pred(a))


U = pi("X", e, ar(ar(pp("X"), "X"), pp("X")))
tau = lam("t", pp(U), lam("X", e, lam("f", ar(pp("X"), "X"),
          lam("p", pred("X"), ap("t", lam("w", U,
          ap("p", ap("f", ap("w", "X", "f")))))))))


def sigma(x):
    return ap(x, U, tau)


def d(x):
    return ap(tau, sigma(x))


def plus(y):
    return lam("x1", U, ap(y, d("x1")))


def step(c):
    return lam("p1", pred(U), ap(c, plus("p1")))


def J(p):
    return pi("x", U, ar(ap(sigma("x"), p), ap(p, "x")))


def E(x):
    return pi("p", pred(U), ar(ap(sigma(x), "p"), pp(ap("p", d(x)))))


delta = lam("x", U, ar(E("x"), e))
omega = ap(tau, lam("p", pred(U), J("p")))


def mark(m):
    return ap(lam("w", e, e), pack(e, m))


def defs():
    k = bind(pi, [("x", U), ("c", E("x")), ("f", pred(E("x")))],
             mark(ap("f", "c")))
    c = bind(pi, [("p", pred(U)), ("h", J("p")), ("l", pred(ap("p", omega)))],
             mark(ap("l", ap("h", omega, plus("h")))))
    h = bind(pi, [("x", U), ("y", ap(sigma("x"), delta)), ("c", E("x"))],
             mark(ap("c", delta, "y", ap("K", d("x"), step("c")))))
    return [("K", k), ("C", c), ("H", h)]


@cache
def proof(g, m):
    """R assignment, with reduction to e at a lambda if possible by head steps."""
    if m == e:
        return e
    if isinstance(m, int):
        return g[m]
    kind, a, b = m
    x = proof(g, a)
    if kind == "app":
        p = head(x)
        assert p[0] == "pi"
        t = proof(g, b)
        assert p[1] == t or normal(p[1]) == normal(t)
        return replace(p[2], 0, b)
    assert head(x) == e
    gg = extend(g, a)
    y = proof(gg, b)
    if kind == "pi":
        assert head(y) == e
        return e
    assert kind == "lam"
    if head(y) == e:
        y = e
    assert head(proof(gg, y)) == e
    return ("pi", a, y)


def check(n):
    g, ns = (), ()
    for name, t in defs():
        s = raw(t, ns)
        assert proof(g, s) == e
        ns, g = (name,) + ns, extend(g, s)
    x, c, h = omega, "C", "H"
    for i in range(n):
        a = ap(c, delta, h, ap("K", x, step(c)))
        b = ap("K", x, step(c), ap(h, omega, plus(h)))
        z = ap(h, omega, plus(h), step(c))
        x, c, h = d(x), step(c), plus(h)
        nxt = ap(c, delta, h, ap("K", x, step(c)))
        for src, dst in [(a, b), (b, z), (z, nxt)]:
            r = raw(mark(dst), ns)
            assert proof(g, raw(src, ns)) == r
            assert proof(g, r) == e
            assert weak_step(r) == e
    print(json.dumps(dict(stages=n, steps=3*n, proofs=proof.cache_info().currsize)))


if __name__ == "__main__":
    check(3)
