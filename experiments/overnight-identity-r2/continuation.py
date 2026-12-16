"""§§82, 97 and 99. Three first returns using the C018 indices. Positive R proofs only."""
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


def E(x, r=e):
    out = ar(ar(ap("p", d(x)), r), r)
    return pi("p", pred(U), ar(ap(sigma(x), "p"), out))


def diagonal(r=e):
    return lam("x", U, ar(E("x", r), r))


omega = ap(tau, lam("p", pred(U), J("p")))


def mark(m, r=e):
    return ap(lam("w", e, r), pack(r, m))


def defs(r=e):
    delta = diagonal(r)
    k = bind(pi, [("x", U), ("c", E("x", r)), ("f", ar(E("x", r), r))],
             mark(ap("f", "c"), r))
    c = bind(pi, [("p", pred(U)), ("h", J("p")), ("l", ar(ap("p", omega), r))],
             mark(ap("l", ap("h", omega, plus("h"))), r))
    h = bind(pi, [("x", U), ("y", ap(sigma("x"), delta)), ("c", E("x", r))],
             mark(ap("c", delta, "y", ap("K", d("x"), step("c"))), r))
    return [("K", k), ("C", c), ("H", h)]


normal_exit = pi("k", ar(ar(e, e), e), ap("k", lam("z", e, "z")))
stops = {e, ("pi", e, e), raw(normal_exit)}


@cache
def proof(g, m):
    """R assignment. At a lambda prefer one of the three fixed head reducts."""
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
    if head(y) in stops:
        y = head(y)
    assert head(proof(gg, y)) == e
    return ("pi", a, y)


def check(n, answer=e):
    delta = diagonal(answer)
    g, ns = (), ()
    for name, t in defs(answer):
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
            r = raw(mark(dst, answer), ns)
            assert proof(g, raw(src, ns)) == r
            assert proof(g, r) == e
            assert weak_step(r) == raw(answer)
    print(json.dumps(dict(stages=n, steps=3*n, proofs=proof.cache_info().currsize)))


if __name__ == "__main__":
    check(3)
    check(3, ar(e, e))
    check(3, normal_exit)
