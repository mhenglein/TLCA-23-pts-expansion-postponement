"""§§56–57. Check which input a sorted introduction needs in a normal proof."""
from functools import cache
import json

from arguments import context, extend, identity, normal
from boundary import steps
from check import S as e, P as other, ap, ar, lam, pi, raw, replace
from predicate import G, H, M, b, pack, ve
from returns import bind, make_checker, redexes, under
from selector import cone, tree


@cache
def inspect(g, t, slot):
    """Common rules with exact normal assignments. Count only stored codomains."""
    assert redexes(t) == 0
    if t == e:
        return e, frozenset()
    if isinstance(t, int):
        return g[t], frozenset()
    tag, a, bdy = t
    u, x = inspect(g, a, slot)
    if tag == "app":
        v, y = inspect(g, bdy, slot)
        assert u[0] == "pi" and u[1] == v
        result = replace(u[2], 0, bdy)
        assert not redexes(result)
        return result, x | y
    assert u == e
    tail = extend(g, a)
    v, y = inspect(tail, bdy, slot+1)
    if tag == "pi":
        assert v == e
        return e, x | y
    assert tag == "lam"
    w, store = inspect(tail, v, slot+1)
    assert w == e
    direct = {0} if bdy == slot+1 else set()
    return ("pi", a, v), x | y | direct | {d+1 for d in store}


def layer(t, z, n, wrapped=True):
    if not n:
        return pack(t, z)
    j, r, y = ("j"+str(n), "r"+str(n), "y"+str(n))
    v = layer(t, y, n-1)
    x = ap(j, z)
    ret = ar(e, v) if wrapped else v
    m = lam("d", e, x) if wrapped else x
    return pi(j, pi(y, t, v), pi(r, pi(y, t, ar(ret, e)), ap(r, z, m)))


def depths(n):
    ctx, names = context([("T", e), ("z", "T")])
    t = layer("T", "z", n)
    assert inspect(ctx, raw(t, names), 0) == (e, {n})
    if n:
        free = layer("T", "z", n, False)
        assert inspect(ctx, raw(free, names), 0) == (e, set())
    # Same specialized input at both generic occurrences. The two assignments
    # are incomparable by reduction. Their common reduct gives the domain join.
    a = ap(lam("x", e, e), e)
    c = ap(identity(e), e)
    assert normal(raw(a)) == normal(raw(c))
    assert raw(a) not in cone(raw(c)) and raw(c) not in cone(raw(a))
    ds = [("v", ap(lam("x", e, ar(e, c)), e))]
    u = layer(a, ve, n)
    for v in [u, layer(a, ve, n, False)]:
        under(ds, tree)(v, e)
    # Force two product outputs at the *same* term in one non-functional table.
    g, ns = context(ds)
    z = raw(u, ns)
    assert make_checker()(g, z)[0] == e
    assert make_checker(other_output=z)(g, z)[0] == other
    return n


def two_pairs(first):
    both = [("X", e), ("x", "X"), ("Y", e), ("y", "Y")]
    x, y = ("X", "x"), ("Y", "y")
    if not first:
        x, y = y, x
    core = ar(layer(*x, 2), layer(*y, 1, False))
    g, ns = context(both)
    masks = [sorted(inspect(g, raw(core, ns), ns.index(z))[1]) for z in ("x", "y")]
    assert masks == ([[2], []] if first else [[], [2]])
    f, p = bind(lam, both, core), bind(pi, both, e)
    assert inspect((), raw(f), 0)[0] == raw(p)
    t = ap("j", "w")
    args = [t, ap("z", e), e, e] if first else [e, e, t, ap("z", e)]
    j = bind(pi, [("j", G), ("w", H), ("z", ar(e, t)), ("r", ar(e, e))],
             ap("r", ap("p", *args)))
    d = lam("p", p, pi("h", j, b))
    w = ap(lam("s", e, ar(e, e)), e)
    ds = [("v", w)]
    assert e in cone(raw(M))
    under(ds, tree)(d, ar(p, e))
    base, ns = context(ds)
    m = raw(ap(d, f), ns)
    states = cone(m)
    assert len(states) == 6
    for k in range(6):
        assert m in states and tree(base, m)[0] == e
        assert len(steps(m)) == int(k < 5) == redexes(m)
        if k < 5:
            m, = steps(m)
    return dict(depths=masks, states=len(states))


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(dict(depths=[depths(i) for i in range(5)],
                          pairs=[two_pairs(i) for i in (False, True)]), sort_keys=True))
