"""§52. Exact and merely convertible returns of projections. Finite R controls."""
from functools import cache
import json

from arguments import extend, identity, normal
from check import P as p, S as e, ap, ar, head, lam, pi, raw, replace
from returns import bind, redexes, weak_step
from selector import cone


TOP = "top"
SORTS = e, p, TOP
AX = {(e, e), (e, TOP), (p, TOP)}
RULE = {(r, e, e) for r in SORTS} | {(e, r, e) for r in SORTS}
RULE |= {(e, TOP, TOP), (TOP, TOP, TOP)}


def sorts(ctx, t):
    return {head(a) for a in assignments(ctx, t) if head(a) in SORTS}


@cache
def assignments(ctx, t):
    """Some R assignments. Keep returns, reduce domains to joins on demand."""
    if isinstance(t, str):
        return frozenset(s for r, s in AX if t == r)
    if isinstance(t, int):
        return frozenset([ctx[t]])
    k, x, y = t
    if k == "app":
        out = set()
        for f in assignments(ctx, x):
            w = head(f)
            if isinstance(w, tuple) and w[0] == "pi":
                if any(normal(a) == normal(w[1]) for a in assignments(ctx, y)):
                    out.add(replace(w[2], 0, y))
        return frozenset(out)
    a = sorts(ctx, x)
    more = extend(ctx, x)
    if k == "pi":
        b = sorts(more, y)
        return frozenset(r for s, t, r in RULE if s in a and t in b)
    assert k == "lam"
    out = set()
    for b in assignments(more, y):
        if any((s, u, v) in RULE for s in a for u in sorts(more, b) for v in SORTS):
            out.add(("pi", x, b))
    return frozenset(out)


def env(ds):
    ctx, names = (), ()
    for x, t in ds:
        a = raw(t, names)
        assert x not in names and sorts(ctx, a)
        ctx, names = extend(ctx, a), (x,) + names
    return ctx, names


def verify(ds, m, t):
    g, ns = env(ds)
    assert raw(t, ns) in assignments(g, raw(m, ns))


def until(t, u):
    for n in range(30):
        if t == u:
            return n
        t = weak_step(t)
        assert t is not None
    raise RuntimeError("path bound exhausted")


D = ar(e, e)
ztype = ar(D, D)
z0 = identity(D)


def left(z):
    return ap(z, lam("r", e, e), e)


def right(z):
    return ap(z, identity(e), e)


X, Y = left("z"), right("z")
X0, Y0 = left(z0), right(z0)
Z = [("z", ztype)]
delta = [("u", X)]
cd = [("d", e)]
C = bind(pi, Z + delta + cd, X)
W = bind(lam, Z + delta + cd, "u")
c0 = lam("f", C, ap("f", z0))
Z1 = [*Z, ("c", ar(C, pi("u", X, ar(e, Y))))]
first = ap("c", W, "u", e)
actual1 = ap(c0, W, "t", e)
C2 = bind(pi, Z1 + delta + cd, Y)
W2 = bind(lam, Z1 + delta + cd, first)
d0 = lam("f", C2, ap("f", z0, c0))
Z2 = [*Z1, ("s", ar(C2, pi("u", X, ar(e, Y))))]
second = ap("s", W2, "u", e)
actual2 = ap(d0, W2, "t", e)


def body(y, a):
    w = pi("k", ar(y, e), ap("k", a))
    return ar(w, p)


def run():
    assert assignments((), TOP) == frozenset()
    assert sorts((), raw(ar(p, p))) == {TOP}
    assert normal(raw(X0)) == normal(raw(Y0)) == e
    assert raw(X0) not in cone(raw(Y0)) and raw(Y0) not in cone(raw(X0))
    for a, t in ((z0, ztype), (W, C), (W2, C2),
                 (c0, ar(C, pi("u", X0, ar(e, X0)))),
                 (d0, ar(C2, pi("u", X0, ar(e, Y0))))):
        verify([], a, t)
        assert redexes(raw(a)) == 0
    verify(Z1 + delta, first, Y)
    verify(Z2 + delta, second, Y)
    ds = [("t", e)]
    verify(ds, actual1, X0)
    verify(ds, actual2, Y0)
    assert raw(X0) not in cone(e)
    # Generic u:X and actual t:e disagree, likewise c's declared and supplied returns.
    for local, y, val in ((Z1 + delta, Y, first), (ds, Y0, actual1), (ds, Y0, actual2)):
        fun = pi("w", y, body(y, "w"))
        test = local + [("v", fun)]
        verify(test, ap("v", val), body(y, val))
        ctx, ns = env(test)
        assert sorts(ctx, raw(body(y, val), ns)) == {e, TOP}
    ctx, ns = env(ds)
    # The top sort may be assigned, but cannot be a binder domain.
    assert not sorts(ctx, TOP)
    n = until(raw(actual2, ns), raw(actual1, ns))
    k = until(raw(actual1, ns), raw("t", ns))
    return dict(first=k, second=n, comparable=False, outputs=[e, TOP],
                generic=2, projections=3)


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(run(), sort_keys=True))
