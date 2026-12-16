"""Normal subjects with a recurring hidden product. Finite witnesses only."""
from functools import cache
import json

from arguments import extend, normal
from check import ap, ar, lam, lift, pi, replace, one_step
from continuation import U, plus, pred, step
from repeated import (read, J, H, omega, delta, e, D, q, r, bracket, bind,
                      weak_step, decl, proof, reuse)
from forced import d as domain


def setup(barrier):
    def factory(a, f, v):
        if barrier:
            j = lam("s", a, bracket(ap(f, "s")))
            k = pi("u", ar(a, e), ar(ar(D, bracket(ap("u", v))), e))
        else:
            j = f
            k = pi("u", ar(a, e), ar(ar(e, ap("u", v)), e))
        b = ap("K", a, v, j)
        t = lam("t", D if barrier else e, b)
        return j, b, t, pi("k", k, ap("k", f, t))

    w = decl if barrier else bind(pi, [("X", e), ("v", "X"), ("j", ar("X", e))],
                                  ap("j", "v"))
    c = bind(lam, [("p", pred(U)), ("h", J("p")), ("v", ap("p", omega))],
             factory(ap("p", omega), ap("h", omega, plus("h")), "v")[-1])
    return factory, read(w, ()), c


@cache
def nf(g, t):
    """Poll's Definition 7 in one sort. Only used for positive proofs."""
    if t == e:
        return e
    if isinstance(t, int):
        return normal(g[t])
    k, a, b = t
    x = nf(g, a)
    if k == "app":
        assert x[0] == "pi" and nf(g, b) == x[1]
        return normal(replace(x[2], 0, b))
    assert x == e
    gg = extend(g, a)
    y = nf(gg, b)
    if k == "pi":
        assert y == e
        return e
    assert k == "lam" and nf(gg, y) == e
    return ("pi", normal(a), y)


def bare(f, v, a):
    """Open test and redex for one exact substitution in the one-sort system."""
    t = ("pi", a, e)
    k = ("pi", t, ("pi", ("pi", e, lift(ap(0, lift(v)))), e))
    # In K,x,k,t the indices are 3,2,1,0.
    body = ("lam", e, ap(3, lift(lift(lift(a))), lift(lift(lift(v))), 2))
    test = ("pi", lift(k), ap(0, 1, body))
    redex = ap(("lam", t, test), f)
    return test, redex


def run(barrier, n):
    factory, w, c = setup(barrier)
    g = extend((), w)
    assert normal(w) == w
    if barrier:
        assert e in proof((), w)
    else:
        assert nf((), w) == e
    op, h = delta, H
    sizes = []
    for i in range(n):
        v, tail = step(c), plus(h)
        a, f = ap(op, omega), ap(h, omega, tail)
        j, b, t, m = factory(a, f, v)
        aa, ff, vv, jj, bb, tt, mm = (normal(read(s)) for s in (a, f, v, j, b, t, m))
        z = ap(ff, vv)
        if i:
            assert last == mm
        if barrier:
            for part in (aa, ff, vv, jj, bb):
                reuse(g, part)
            assert ("pi", aa, e) in proof(g, ff)
            assert aa in proof(g, vv)
            call = ap(jj, vv)
            assert call in proof(g, bb)
            opened = weak_step(call)
            assert opened == ("pi", r, lift(weak_step(z)))
            assert q in proof(g, opened)
            assert ("pi", domain, lift(opened)) in proof(g, tt)
            assert e in proof(g, mm)
            z = weak_step(z)
        else:
            assert nf(g, aa) == e
            assert nf((), ff) == ("pi", aa, e)
            assert nf(g, vv) == aa
            test, redex = bare(ff, vv, aa)
            assert normal(test) == test and normal(redex[1]) == redex[1]
            assert normal(redex[2]) == redex[2]
            assert replace(test, 0, ff) == mm and normal(mm) == mm
            assert nf(extend(g, ("pi", aa, e)), test) == e
            assert nf(g, redex) == e and one_step(redex, mm)
            assert nf((), ("pi", w, redex)) == e
            assert nf(g, bb) == normal(z) and z in proof(g, bb)
            assert e in proof(g, z) and ("pi", e, lift(z)) in proof(g, tt)
            assert e in proof(g, mm)
        for _ in range(3 if barrier else 4):
            assert z[0] == "app"
            z = weak_step(z)
        assert z[0] == "pi"
        last = normal(z)
        sizes.append(nodes(mm))
        op, h, c = plus(op), tail, v
    return sizes


@cache
def nodes(t):
    return 1 if not isinstance(t, tuple) else 1 + nodes(t[1]) + nodes(t[2])


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    print(json.dumps({"one": run(False, 2), "barrier": run(True, 2)}))
