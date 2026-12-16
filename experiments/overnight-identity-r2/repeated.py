"""Infinite hidden returns. Finite R witnesses using the table of §89."""
from functools import cache
import json

from arguments import extend
from check import ap, ar, equal, head, lam, lift, pi, replace
from continuation import U, d, plus, pred, sigma, step, tau
from forced import ax, e, p, q, r, rules, d as barrier
from returns import bind, weak_step

# continuation uses "0" for e and lowercase "p", "c" as bound names.
# Use explicit tags here for the added sorts.
P, R, D = "@p", "@r", "@d"


def read(t, names=("K",)):
    if isinstance(t, str):
        table = {"0": e, e: e, P: p, R: r, D: barrier}
        return table[t] if t in table else names.index(t)
    if t[0] == "app":
        return ap(read(t[1], names), read(t[2], names))
    k, x, a, b = t
    return k, read(a, names), read(b, (x,) + names)


base = {}


@cache
def proof(g, t):
    """Compute some R typings. Only positive membership is used."""
    if len(g) > 1 and g[-1] == read_decl and (len(g), t) in base:
        return base[len(g), t]
    if isinstance(t, str):
        return frozenset([ax[t]]) if t in ax else frozenset()
    if isinstance(t, int):
        return frozenset([g[t]])
    k, a, b = t
    left = proof(g, a)
    out = set()
    if k == "app":
        for typ in left:
            h = head(typ)
            if not isinstance(h, tuple) or h[0] != "pi":
                continue
            other = proof(g, b)
            if any(equal(h[1], v) for v in other):
                out.add(replace(h[2], 0, b))
    elif left:
        right = proof(extend(g, a), b)
        if k == "pi":
            out.update(z for x, y, z in rules if x in left and y in right)
        else:
            assert k == "lam"
            for typ in right:
                choice = head(typ) if a == barrier else typ
                product = ("pi", a, choice)
                if proof(g, product):
                    out.add(product)
    return frozenset(out)


def J(pred0):
    return pi("x", U, ar(ap(sigma("x"), pred0), ar(ap(pred0, "x"), e)))


def E(x):
    return pi("p", pred(U), ar(ap(sigma(x), "p"), ar(ap("p", d(x)), e)))


def bracket(w):
    return ar(R, w)


def factory(a, f, v):
    z = ap(f, v)
    j = lam("s", a, bracket(ap(f, "s")))
    b = ap("K", a, v, j)
    k = ar(ar(D, bracket(z)), e)
    frame = pi("k", k, ap("k", lam("t", D, b)))
    return z, j, b, k, frame


omega = ap(tau, lam("p", pred(U), J("p")))
delta = lam("x", U, E("x"))
decl = bind(pi, [("X", e), ("v", "X"), ("j", ar("X", P))], ap("j", "v"))
C = bind(lam, [("p", pred(U)), ("h", J("p")), ("v", ap("p", omega))],
         factory(ap("p", omega), ap("h", omega, plus("h")), "v")[-1])
H = bind(lam, [("x", U), ("y", ap(sigma("x"), delta)), ("c", E("x"))],
         ap("c", delta, "y", step("c")))


read_decl = read(decl, ())


def reuse(g, t, limit=14):
    """Record simple weakenings of a proof in the one-variable prefix."""
    assert g == (read_decl,)
    types = proof(g, t)
    assert types
    for width in range(2, limit + 1):
        t, types = lift(t), frozenset(lift(v) for v in types)
        base[width, t] = types


def run(n):
    w = read_decl
    assert e in proof((), w)
    g = extend((), w)
    for term in (U, tau, omega, delta, C, H):
        reuse(g, read(term))
    op, c, h = delta, C, H
    lengths = []
    stages = []
    for i in range(n + 1):
        v, tail = step(c), plus(h)
        z, j, b, k, frame = factory(ap(op, omega), ap(h, omega, tail), v)
        a = ap(c, delta, h, v)
        a0, z0, b0, k0, f0, call, visible = map(
            read, (a, z, b, k, frame, ap(j, v), bracket(z)))
        assert e in proof(g, a0) and e in proof(g, z0)
        assert call in proof(g, b0)
        assert p in proof(g, call)
        assert weak_step(call) == visible
        assert q in proof(g, visible)
        assert head(a0) == f0 and e in proof(g, f0)
        assert ("pi", barrier, lift(visible)) in proof(g, read(lam("t", D, b)))
        stages.append((a0, z0, b0, k0, f0))
        for t in (read(v), read(tail), z0, f0):
            reuse(g, t)
        c, h, op = v, tail, plus(op)

    for (a, z, b, k, frame), (next_a, _, _, _, next_frame) in zip(stages, stages[1:]):
        t, mid = z, None
        length = 0
        while t != next_frame and length < 80:
            t = weak_step(t)
            length += 1
            assert t is not None
            if t == next_a:
                mid = length
        assert mid is not None and t == next_frame
        # A second possible choice at the same introduction. The assigned
        # codomain [z] reduces to [next_frame] as checked above. Weaken
        # the following sorting past k and t, then join at the call to k.
        deeper = ("pi", r, lift(next_frame))
        assert q in proof(g, deeper)
        expected = ("pi", barrier, lift(deeper))
        assert equal(k[1], expected) and e in proof(g, expected)
        lengths.append((mid, length - mid))
    print(json.dumps(dict(stages=n, lengths=lengths, cache=proof.cache_info().currsize)))


if __name__ == "__main__":
    run(3)
