"""§§89–91. Positive R derivations and exact forced returns on finite controls."""
from functools import cache
import json

from arguments import extend, normal
from check import ap, ar, head, lam, lift, pi, replace
from returns import weak_step
from selector import cone

e, c, r, p, q, d, alpha = "e", "c", "r", "p", "q", "d", "alpha"
ax = {e: e, r: c, p: e, d: alpha}
rules = {(e, e, e), (c, e, p), (c, e, q), (alpha, q, e),
         (q, e, e), (e, p, e), (p, e, e)}
sorts = {e, c, r, p, q, d, alpha}


def db(t, ns=()):
    if isinstance(t, str):
        return t if t in sorts else ns.index(t)
    if t[0] == "app":
        return ap(db(t[1], ns), db(t[2], ns))
    k, x, a, b = t
    return k, db(a, ns), db(b, (x,) + ns)


@cache
def proof(g, t):
    """A few R choices. Failure to find a type here proves nothing."""
    if isinstance(t, str):
        return frozenset([ax[t]]) if t in ax else frozenset()
    if isinstance(t, int):
        return frozenset([g[t]])
    k, a, b = t
    out = set()
    left = proof(g, a)
    if k == "app":
        # Preserve the written result even when the domains need a join.
        for typ in left:
            v = head(typ)
            if not isinstance(v, tuple) or v[0] != "pi":
                continue
            if any(normal(s) == normal(v[1]) for s in proof(g, b)):
                out.add(replace(v[2], 0, b))
    elif left:
        right = proof(extend(g, a), b)
        if k == "pi":
            out.update(z for x, y, z in rules if x in left and y in right)
        else:
            assert k == "lam"
            for s in right:
                for ret in {s, head(s)}:
                    product = ("pi", a, ret)
                    if proof(g, product):
                        out.add(product)
    return frozenset(out)


def test(n, fixed, shortcut=False):
    a, u, b = e, e, "x"
    if fixed:
        def j(old):
            body = ap(lam("z", "X", "z"), "y") if old else "y"
            return pi("X", e, pi("m", ar("X", e), pi("y", "X", ap("m", body))))
        a = ar(j(False), j(True))
        u = lam("s", j(False), "s")
        b = pi("v", ar(a, e), ap("v", "x"))
    g, ns = (), ()

    def read(t):
        return db(t, ns)

    def check(t, typ):
        assert read(typ) in proof(g, read(t))

    def bind(name, typ):
        nonlocal g, ns
        check(typ, e)
        g, ns = extend(g, read(typ)), (name,) + ns

    for i in range(n):
        l = ar(a, p)
        j0 = lam("x", a, ar(r, b))
        m = ap(lam("x", a, b), u)
        w = ar(r, m)
        call = ap(j0, u)
        first = weak_step(read(call))
        assert first[0:2] == ("pi", r) and first == head(read(call))
        check(l, e)
        check(j0, l)
        check(m, e)
        check(call, p)
        if shortcut:
            # Adding q:e admits the other formation of the operator itself.
            check(call, q)
            return True
        check(w, q)
        assert proof(g, first) == {p, q}
        assert lift(weak_step(read(m))) == first[2]
        if i == 0:
            assert all(t[0] == "pi" and t in cone(first)
                       for t in cone(read(call)) if q in proof(g, t))
            htype = pi("f", l, ap("f", u))
        else:
            htype = ap(lam("f", old_l, pi("g", ar(ap("f", old_u), p),
                       ap("g", ap(old_h, "f")))), old_j)
            assert head(read(htype))[1] != read(l)
            assert normal(head(read(htype))[1]) == normal(read(l))
            assert first[2] == lift(read(old_request))
        h = f"h{i}"
        bind(h, htype)
        v = ap(h, j0)
        check(v, call)

        def package(y):
            return pi("k", ar(ar(d, w), e), ap("k", lam("t", d, y)))

        request = package(v)
        check(request, e)
        # Read the forced product in the new context with h.
        assert ("pi", d, lift(head(read(call)))) in proof(g, read(lam("t", d, v)))
        operator = lam("f", l, lam("G", ar(ap("f", u), e),
                       ap("G", ap(h, "f"))))
        value = lam("x", w, ar(e, package("x")))
        hidden = ap(operator, j0, value)
        check(hidden, e)
        path = read(hidden)
        for _ in range(3):
            assert path[0] == "app"
            path = weak_step(path)
        assert path == read(ar(e, request))
        # Only the last hidden product is a declaration in this telescope.
        if i == n - 1:
            bind("z0", hidden)
            check(ap("z0", e), request)
            check(lam("w0", e, ap("z0", e)), ar(e, request))
        old_l, old_u, old_h, old_j, old_request = l, u, h, j0, request
        a, u, b = w, v, package("x")
    return n


if __name__ == "__main__":
    assert q not in ax and {v for x, v, _ in rules if x == alpha} == {q}
    results = {"simple": test(3, False), "fixed": test(3, True)}
    ax[q] = e
    proof.cache_clear()
    results["add_q:e"] = test(1, True, shortcut=True)
    print(json.dumps(results))
