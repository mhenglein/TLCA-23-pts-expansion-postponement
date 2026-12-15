"""§§84–86. Sorts reachable on small instances. No completeness claim from search."""
import json
from functools import cache

from arguments import extend
from check import ap, head, lift, replace
from selector import cone

ax = {"0": {"0", "1"}, "1": {"1"}, "a": {"0"}, "t": {"1", "a"}}
rules = {("0", "0", "0"), ("1", "0", "1"), ("1", "1", "0"),
         ("a", "a", "1")}


@cache
def cuts(t):
    """Leave, expose a sort, or split at the first product."""
    p = head(t)
    out = {t}
    if isinstance(p, str):
        out.add(p)
    elif isinstance(p, tuple) and p[0] == "pi":
        out.update(("pi", a, b) for a in cuts(p[1]) for b in cuts(p[2]))
    return frozenset(out)


@cache
def types(g, t):
    """R assignments by literal matching, including reduction at each node."""
    if isinstance(t, str):
        return frozenset(ax[t])
    if isinstance(t, int):
        return cone(g[t])
    k, a, b = t
    left = types(g, a)
    out = set()
    if k == "app":
        right = types(g, b)
        for p in left:
            if isinstance(p, tuple) and p[0] == "pi" and p[1] in right:
                out.update(cone(replace(p[2], 0, b)))
    elif k == "pi":
        right = types(extend(g, a), b)
        out.update(s for p, q, s in rules if p in left and q in right)
    else:
        assert k == "lam"
        for v in types(extend(g, a), b):
            u = ("pi", a, v)
            if types(g, u):
                out.update(cone(u))
    return frozenset(out)


def depth(n):
    # V:1, d:0. Use V under any number of binders.
    g = ("0", "1")
    b = ap(("lam", "1", 0), "0")

    def build(count, k):
        if count == 0:
            return b
        return ("pi", 1 + k, ("pi", b, build(count - 1, k + 2)))

    t = build(n, 0)
    assert types(g, t) == {"1"}
    candidates = cuts(t)
    assert candidates == cone(t) and len(candidates) == 2 ** (n + 1)
    flips = [u for u in candidates if "0" in types(g, u)]
    assert len(flips) == 2**n
    for v in flips:
        for _ in range(2 * n):
            v = v[2]
        assert v == "0"
    if n <= 3:
        # Under z:T the lambda has domain d. It must shorten z's type.
        z = extend(g, t)
        assert types(z, ("lam", 1, 1)) == {("pi", 1, lift(lift(t))) for t in flips}
    return 2 * n


def hidden():
    # d:0, u:d and f:L. Under y:f 0 the code is (λr:d.λx:f 0.t) u y.
    d = extend((), "0")
    base = extend(d, 0)
    l = ("pi", "1", "1")
    i = ("lam", "1", 0)
    assert types(base, i) == {l} and types(base, l) == {"0"}
    generic = extend(base, l)
    arg = ap(0, "0")
    m = ap(("lam", 3, ("lam", ap(2, "0"), "t")), 2, 0)
    rg = extend(generic, arg)
    assert types(rg, m) == {"1"}
    # Realize the expression as a pair of projections.
    v = ("pi", l, ("pi", arg, m))
    assert types(base, v) == {"0"}
    op = extend(base, v)
    y = ap(i, "0")
    actual = extend(op, y)
    ins = ap(("lam", 3, ("lam", y, "t")), 2, 0)
    assert ins in types(actual, ap(1, i, 0))
    assert types(actual, ins) == {"1", "a"}
    assert types(actual, ("pi", ins, replace(ins, 0, None))) == {"0", "1"}
    # The application path chooses the a result. Only one opening works.
    under = extend(actual, 3)
    p = ("pi", y, "a")
    values = {t for t in cuts(p) if "0" in types(under, t)}
    assert types(under, p) == {"1"}
    assert values == {("pi", "0", "a")}
    assert types(actual, ("pi", 3, p)) == set()
    assert types(actual, ("pi", 3, next(iter(values)))) == {"0"}
    assert head(ins) == "t" and types(actual, "t") == {"1", "a"}
    return dict(before=sorted(types(rg, m)), after=sorted(types(actual, ins)))


if __name__ == "__main__":
    print(json.dumps(dict(depths=[depth(n) for n in range(7)], hidden=hidden())))
