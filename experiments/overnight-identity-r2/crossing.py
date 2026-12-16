"""§§79–81. Positive examples for descent, a crossing and a forced shortening."""
import json
from functools import cache

from arguments import context, extend, identity
from check import S as e, ap, ar, head, lam, pi, raw, replace
from predicate import pack
from returns import weak_step
from selector import cone, tree


def number(t, path=(), out=None):
    """Source position by path, not by equality of repeated syntax."""
    if out is None:
        out = {}
    if isinstance(t, tuple):
        number(t[1], path + (1,), out)
        number(t[2], path + (2,), out)
    out[path] = len(out) + 1
    return out


def weight(n, i, *supplied):
    v = list(max(supplied, default=(0,) * n))
    v[n - i] += 1
    return tuple(v)


def crossing():
    # The declaration of y occurs strictly after the template inside V.
    def poly(b):
        return pi("T", e, pi("x", "T", b))

    s = ap(identity(e), e)
    l = poly(s)
    y = poly(ap(lam("z", "T", e), "x"))
    generic = pack(e, ap("f", l, "f"))
    v = pi("f", l, generic)
    ds = [("v", v), ("y", y)]
    g, ns = context(ds)
    body = ap("v", "y")
    m = lam("d", e, body)
    call = ap("y", l, "y")
    target = pack(e, call)
    value = ap(lam("z", l, e), "y")
    assert tree(g, raw(m, ns))[0] == raw(ar(e, target), ns)
    assert tree(g, raw(target, ns))[0] == e
    assert tree(g, raw(call, ns))[0] == raw(value, ns)
    orig, vs = context([("f", l)])
    assert tree(orig, raw(ap("f", l, "f"), vs))[0] == raw(s, vs)
    a, b = raw(value, ns), raw(s, ns)
    assert a not in cone(b) and b not in cone(a)
    assert head(a) == head(b) == e
    # Read the context then subject in postorder, with two harmless
    # extra positions for the enclosing products at the very end.
    src = raw(pi("v", v, pi("y", y, m)))
    pos = number(src)
    i = pos[1, 2]                 # generic package
    j = pos[2, 1, 2, 2]           # return in the declaration of y
    k = pos[2, 2, 2, 2]           # supplied y in v y
    assert i < j < k
    n = len(pos)
    actual = weight(n, k)
    before = weight(n, i, actual)
    # Even using y directly as the x image, omitting the f alias and
    # the other supplied argument, gives this much weight.
    assert weight(n, j, actual) > before
    return dict(positions=[i, j, k], actual_states=len(cone(a)),
                generic_states=len(cone(b)))


def local():
    # A finite run through hidden products, with untouched arguments.
    def stage(w, label):
        return pi("v", w, pack(label, ap("v", e)))

    t = e
    for _ in range(3):
        w = ap(lam("X", e, ar(e, "X")), t)
        assert weak_step(raw(w)) == raw(ar(e, t))
        t = stage(w, t)
    assert tree((), raw(t))[0] == e
    a, sizes = raw(t), []
    for _ in range(3):
        sizes.append(len(number(a)))
        prod = weak_step(a[1])
        assert prod[0] == "pi" and prod[1] == e
        a = replace(prod[2], 0, e)
    assert a == e
    # P of a matched lambda keeps the declared type, including redexes.
    r = ap(identity(e), e)
    d = ap(lam("x", r, "x"), e)
    assert tree((), raw(d))[0] == raw(r) != tree((), e)[0]
    return sizes


def multivalued():
    # Collect R assignments on these finite examples. Domain matching
    # uses literal assignments. The plan exclusion is an ordinary proof.
    ax = {"r": {"r"}, "D": {"d"}, "s": {"p", "q"},
          "p": {"p"}, "q": {"q"}}
    rules = {("r", "p", "u"), ("d", "q", "v"),
             ("v", "r", "u"), ("r", "r", "u")}

    @cache
    def types(g, t, allow):
        out = set()
        if isinstance(t, int):
            out.add(g[t])
        elif isinstance(t, str):
            out.update(ax.get(t, ()))
        else:
            tag, x, y = t
            left = types(g, x, allow)
            if tag == "app":
                right = types(g, y, allow)
                out.update(replace(p[2], 0, y) for p in left
                           if isinstance(p, tuple) and p[0] == "pi" and p[1] in right)
            else:
                gg = extend(g, x)
                right = types(gg, y, allow)
                if tag == "pi":
                    out.update(c for a, b, c in rules if a in left and b in right)
                else:
                    assert tag == "lam"
                    for v in right:
                        if types(g, ("pi", x, v), allow):
                            out.add(("pi", x, v))
        if allow:
            return frozenset(v for u in out for v in cone(u))
        return frozenset(out)

    w = ap(("lam", "r", "s"), "r")
    fun = ("pi", "D", "s")
    k = ("pi", fun, "r")
    assert types((), w, True) == {"p"} and head(w) == "s"
    assert types((), k, True) == {"u"}
    g = (k, w)
    sub = ("lam", "D", 2)             # λy:D.z, under z:W,k:K
    call = ap(0, sub)
    assert types(g, ("pi", "D", w), True) == set()
    assert types(g, fun, True) == {"v"}
    assert types(g, sub, True) == {fun}
    assert types(g, call, True) == {"r"} and not types(g, call, False)
    assert types(extend(g, "D"), 2, True) == {w, "s"}
    # The sort judgment can itself be a request under a fresh binder.
    assert types(g, ("pi", call, replace(call, 0, None)), True) == {"u"}
    return dict(assignment=sorted(types((), w, True)), before=0,
                after=len(types(g, sub, True)))


if __name__ == "__main__":
    print(json.dumps(dict(local=local(), crossing=crossing(),
                          multivalued=multivalued()), sort_keys=True))
