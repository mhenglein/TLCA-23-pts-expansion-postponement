"""Draft #137. A single bare operand in a normal product, §131.

Use the same de Bruijn syntax and check only positive typings and the
syntactic hypotheses of the exclusion. No negative typing by search.
"""
from functools import cache
import json

from hidden import before, redexes, split_pi, trail, uses, var
from paired import (C, CT, H, HT, app, arr, check, ct, delta, delta1,
                    digest, e, free, lam, lift, loose, nfcheck, node, nodes,
                    normal, pi, plug, spine, step, steps, wh)


@cache
def build():
    c, h = normal(CT), normal(HT)
    a = before(c)
    u = normal(C)
    t = normal(ct(pi, lambda *_: e))

    def d(f):
        return ct(pi, lambda *z: app(f, *z))

    def k(f):
        return ct(pi, lambda *z: arr(arr(e, app(f, *z)), e))

    def test(f, y):
        def end(r, l):
            xs = delta, delta1, H, l, step(C), step(r)
            return pi(k(f), lambda j:
                      app(j, *xs, lam(e, lambda _: app(y, *xs))))
        return pi(c, lambda r: pi(h, lambda l: end(r, l)))

    z = normal(pi(t, lambda f: arr(d(f), e)))
    w = lam(c, lambda r: lam(z, lambda b: app(b, u, r)))

    def fun(j):
        def last(f, y):
            b = arr(e, test(f, y))
            return b if j == 1 else arr(b, e)
        return normal(lam(t, lambda f: lam(d(f), lambda y: last(f, y))))

    left, right = fun(1), fun(2)
    arg = arr(c, arr(z, e))

    def decl(v):
        return pi(arg, lambda s: pi(z, lambda b: app(s, v, b)))

    def inside(x):
        return app(x, w, right, lam(e, lambda _: app(x, w, left, e)))

    def close(ty):
        return pi(ty, lambda v: pi(decl(v), inside))

    return c, h, a, t, u, z, arg, w, left, right, close(a), close(c)


@cache
def leaves(ctx, t, i, reduced):
    """Count distinguished lookups in the tree, including lambda premises."""
    # Lift a closed term's proof from the empty context.
    if not loose[t]:
        return 0, ()
    tag, x, y = nodes[t]
    if tag == "var":
        return int(i == x), ()
    closed = ()
    if tag == "lam":
        # The second proof is for the product as subject. For the optional
        # shorter codomain, also check the new product after reducing.
        product = check(ctx, t)
        domain, codomain = split_pi(product)
        assert domain == x
        if uses(codomain, i+1):
            if reduced:
                codomain = normal(codomain)
                product = node("pi", domain, codomain)
                assert check(ctx, product) == e
            closed = (codomain,)
        a, u = leaves(ctx, product, i, reduced)
    else:
        a, u = leaves(ctx, x, i, reduced)
    if tag == "app":
        b, v = leaves(ctx, y, i, reduced)
    else:
        b, v = leaves(ctx+(x,), y, i+1, reduced)
    return a+b, closed+u+v


def run():
    c, h, a, t, u, z, arg, w, l, r, old, new = build()
    assert not any(loose[m] or free[m] for m in (a, c, old, new))
    assert redexes(old) == 1 and redexes(new) == 0 and normal(old) == new
    assert normal(a) == c and nfcheck((), u) == t
    assert nfcheck((), l) == nfcheck((), r) == z and nfcheck((), w) == arg
    assert check((), old) == e and check((), c) == check((), a) == e
    _, m = split_pi(new)
    assert split_pi(old) == (a, m)
    decl, b = split_pi(m)
    assert uses(m, 0) == uses(decl, 0) == 1 and uses(b, 1) == 0
    assert decl == node("pi", arg, node("pi", z, app(var(1), var(2), var(0))))
    for ty in (a, c):
        assert check((ty,), decl) == e
        assert check((ty, arg), app(var(0), var(1))) == arr(z, e)

    ctx = (a, decl)
    sites = []
    for j in (l, r):
        call = app(var(0), w, j)
        assignment = app(w, var(1), j)
        assert check(ctx, call) == assignment
        assert steps(assignment, 2) == app(j, u, var(1))
        assert steps(assignment, 4) == wh(assignment)
        sites.append(wh(assignment))
    dx, shifted = split_pi(sites[0])
    ret = plug(shifted, e)
    assert dx == e and shifted == lift(ret)
    assert sites[1] == node("pi", sites[0], e)
    d = normal(ret)
    assert check(ctx, ret) == check(ctx, d) == e
    assert redexes(d) == 0 and uses(d, 1) == 1
    assert check(ctx, app(var(0), w, l, e)) == ret
    # The head and the two persistent arguments are now v, l and a path
    # from d, in the order v,h,d,l below two more binders.
    dc, inner = split_pi(d)
    dh, core = split_pi(inner)
    assert (dc, dh) == (c, h)
    _, pair = split_pi(core)
    head, args = spine(pair)
    assert head == var(0) and len(args) == 7 and nodes[args[6]][:2] == ("lam", e)
    f, xs = spine(nodes[args[6]][2])
    assert f == var(5) and xs == tuple(lift(x) for x in args[:6])
    assert args[3] == var(1)
    assert trail(xs[3], {2}) and trail(xs[5], {3})
    for reduced, expected in ((False, ret), (True, d)):
        count, stored = leaves((a,), m, 0, reduced)
        assert count == 2 and stored == (lift(expected),)
    return {"old": digest(old).hex(), "new": digest(new).hex(),
            "written": uses(m, 0), "lookups": count, "stored": len(stored)}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
