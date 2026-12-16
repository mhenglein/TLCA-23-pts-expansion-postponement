"""§§100–102. Fresh-variable tests in the table of §89 and in one sort."""
from functools import cache
import json

from arguments import extend, normal
from check import ap, ar, head, lam, lift, pi
from forced import d, db, e, p, proof, r


def eta(u, count=1):
    for _ in range(count):
        u = ("lam", e, ap(lift(u), 0))
    return u


@cache
def copy(u, count=1):
    """Collapse sort names and insert 'count' tests at each d body."""
    if isinstance(u, int):
        return u
    if isinstance(u, str):
        return e
    k, a, b = u
    body = copy(b, count)
    if k == "lam" and a == d:
        body = eta(body, count)
    return k, copy(a, count), body


def one(g, u, count):
    return proof(tuple(copy(t, count) for t in g), copy(u, count))


def chain(stages):
    a, argument, b = e, e, "x"
    g, names = (), ()

    def read(u):
        return db(u, names)

    for i in range(stages):
        l = ar(a, p)
        j = lam("x", a, ar(r, b))
        w = ar(r, ap(lam("x", a, b), argument))
        if i == 0:
            declaration = pi("f", l, ap("f", argument))
        else:
            declaration = ap(lam("f", last_l, pi("g", ar(ap("f", last_argument), p),
                             ap("g", ap(last_h, "f")))), last_j)
        h = f"h{i}"
        v = ap(h, j)
        decl = read(declaration)
        assert e in proof(g, decl)
        for count in (0, 1, 2):
            assert e in one(g, decl, count)
        g, names = extend(g, decl), (h,) + names

        def package(y):
            return pi("k", ar(ar(d, w), e), ap("k", lam("t", d, y)))

        ret = read(ap(j, argument))
        outer = read(lam("t", d, v))
        assert ("pi", d, lift(head(ret))) in proof(g, outer)
        assert ("pi", e, lift(copy(ret, 0))) in one(g, outer, 0)
        for count in (1, 2):
            typ = ("pi", e, lift(head(copy(ret, count))))
            assert typ in one(g, outer, count)
        request = read(package(v))
        operator = lam("f", l, lam("G", ar(ap("f", argument), e),
                                   ap("G", ap(h, "f"))))
        hidden = read(ap(operator, j, lam("x", w, ar(e, package("x")))))
        for count in (0, 1, 2):
            assert e in one(g, request, count)
            assert e in one(g, hidden, count)
            assert head(copy(hidden, count)) == ("pi", e, lift(copy(request, count)))
        last_l, last_argument, last_h, last_j = l, argument, h, j
        a, argument, b = w, v, package("x")
    return stages


def disagreement():
    w, l = ar(r, e), ar(e, p)
    j = lam("x", e, w)
    z = lam("t", d, ap("h", j))
    decls = [
        ("h", pi("f", l, ap("f", e))),
        ("G", pi("X", p, ar("X", e))),
        ("F", pi("f", l, ap("G", ap("f", e), ap("h", "f")))),
        ("y", d),
        ("K", pi("Z", ar(d, w), ar(ap("G", w, ap("Z", "y")), e))),
    ]
    names, g = (), ()
    for x, typ in decls:
        a = db(typ, names)
        assert proof(g, a)
        g, names = extend(g, a), (x,) + names
    m = db(ap("K", z, ap("F", j)), names)
    assert normal(m) == m and all(normal(t) == t for t in g)
    assert e in proof(g, m)
    assert e in one(g, m, 0)
    common = db(ap("G", w, ap("h", j)), names)
    left = db(ap("G", w, ap(z, "y")), names)
    right = db(ap("G", ap(j, e), ap("h", j)), names)
    assert normal(left) == normal(right) == common
    controls = []
    for count in (1, 2):
        for extra in (0, 1):
            target = copy(left, count)
            target = ap(target[1], eta(target[2], extra))
            source = copy(right, count)
            result = normal(target)
            assert result == ap(copy(common[1]), eta(copy(common[2])))
            assert normal(source) == copy(common)
            assert result != normal(source)
            controls.append([count, extra])
    # With a further argument the new lambda disappears.
    v = ap(lift(db(z, names)), lift(db("y", names)), 0)
    assert normal(copy(v)) == normal(ap(lift(copy(common[2])), 0))
    # A literal lambda return also absorbs the test.
    a = ap(lam("t", d, lam("s", r, e)), "y")
    assert normal(copy(db(a, names))) == copy(db(lam("s", r, e), names))
    return controls


if __name__ == "__main__":
    print(json.dumps({"stages": chain(3), "different_normal_forms": disagreement()}))
