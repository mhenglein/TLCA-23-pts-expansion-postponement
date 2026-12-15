"""§§47–48. Small finite controls for a callback with neutral arguments."""
from collections import deque
from functools import cache
import json

from arguments import context, extend, identity, normal
from boundary import steps
from check import S as e, ap, ar, head, lam, pi, raw, replace
from returns import H, I, develop, redexes, under


@cache
def tree(g, t):
    """One R proof in the one-sort table. Use domain joins at applications."""
    if t == e:
        return e, 0
    if isinstance(t, int):
        return g[t], 0
    kind, x, y = t
    a, _ = tree(g, x)
    if kind == "app":
        p = head(a)
        assert p[0] == "pi" and normal(p[1]) == normal(tree(g, y)[0])
        return replace(p[2], 0, y), 0
    assert head(a) == e
    gg = extend(g, x)
    b, _ = tree(gg, y)
    if kind == "pi":
        assert head(b) == e
        return e, 0
    assert kind == "lam" and head(tree(gg, b)[0]) == e
    return ("pi", x, b), 0


@cache
def cone(t):
    seen, work = {t}, deque([t])
    while work:
        for v in steps(work.popleft()):
            if v not in seen:
                seen.add(v)
                assert len(seen) <= 256
                work.append(v)
    return frozenset(seen)


def shift(t, k, cut=0):
    for _ in range(k):
        t = replace(t, cut, None)
    return t


class Supply:
    def __init__(self, p, original, calls=None, guards=None):
        self.p, self.original, self.guards = p, original, guards
        self.args = calls or original
        self.q = ("lam", p, ap(0, *(shift(c, 1) for c in original)))
        for c, d in zip(self.original, self.args, strict=True):
            assert d in cone(c)

    def dev(self):
        assert self.guards is None
        return Supply(develop(self.p), tuple(map(develop, self.args)))

    def tr(self, t, k=0):
        if t == k:
            return shift(self.q, k)
        if isinstance(t, int):
            return t - (t > k)
        if isinstance(t, str):
            return t
        tag, f, a = t
        if tag == "app" and f == k:
            return self.feed(a, k, 0)
        return tag, self.tr(f, k), self.tr(a, k + (tag != "app"))

    def feed(self, t, k, i):
        if i == len(self.args):
            return self.tr(t, k)
        args = tuple(shift(c, k) for c in self.args)
        if t == k:
            return ap(args[i], *args, *args[i+1:])
        if isinstance(t, tuple) and t[0] == "lam":
            if self.guards is None or t[1] in cone(shift(self.guards[i], k+1-i, i)):
                return replace(self.feed(t[2], k+1, i+1), 0, args[i])
        return ap(self.tr(t, k), *args[i:])


def delayed():
    ident = identity(e)
    a = ap(ident, e)
    bottom = pi("T", e, "T")
    older = [("u", bottom), ("h", ar(e, a))]
    p = pi("w", e, pi("z", ar("w", "w"), "w"))
    q = lam("k", p, ap("k", a, "h"))
    s = ar(p, a)
    source = [*older, ("x", s)]
    d = lam("w", a, lam("z", ar(ap(ident, "w"), "w"), ap("z", ap("u", "w"))))
    m = ap(lam("f", p, ap("x", "f")), d)
    under(older, tree)(q, s)
    under(source, tree)(m, a)
    base, names = context(older)
    src, ns = context(source)
    assert ns == ("x", *names)
    formal = raw(ar("w", "w"), ("w", *names))
    aa, hh = raw(a, names), raw("h", names)
    got = tree(base, hh)[0]
    assert got == raw(ar(e, a), names) != replace(formal, 0, aa)
    assert cone(formal) == {formal}  # No generic change gives the mixed input.
    assert got in cone(replace(formal, 0, aa))
    assert replace(formal, 0, e) in cone(got)
    full = Supply(raw(p, names), (aa, hh))
    part = Supply(full.p, full.original, (e, hh), (e, formal))
    assert part.q == raw(q, names)
    t = raw(m, ns)
    bare = raw(ap("x", d), ns)
    assert bare in cone(t) and full.tr(bare) != part.tr(bare)
    assert part.tr(bare) == raw(ap(d, e, "h"), names)
    # The λ domains below x can both be reduced to the chosen templates.
    aligned = raw(ap("x", lam("w", e, lam("z", ar("w", "w"),
                      ap("z", ap("u", "w"))))), ns)
    assert aligned in cone(bare)
    assert part.tr(aligned) == full.dev().tr(aligned) == raw(ap("h", ap("u", e)), names)
    edges = 0
    for u in cone(t):
        assert tree(src, u)[0] == aa
        assert full.tr(u) in cone(replace(u, 0, full.q))
        assert part.tr(u) in cone(replace(u, 0, part.q))
        assert full.dev().tr(develop(u)) in cone(develop(full.tr(u)))
        assert e in cone(tree(base, part.tr(u))[0])
        for v in steps(u):
            edges += 1
            assert part.tr(v) in cone(part.tr(u))
    # Bare copies keep the unreduced a. Active ones can use e.
    both = pi("k", ar(s, ar(a, e)), ap("k", "x", ap("x", d)))
    under(source, tree)(both, e)
    out = part.tr(raw(both, ns))
    assert out == raw(pi("k", ar(s, ar(a, e)), ap("k", q, ap(d, e, "h"))), names)
    assert tree(base, out)[0] == e
    return dict(source=len(cone(t)), steps=edges, exact=False, joint=True)


def second():
    g = ar(H, e)
    p = ar(e, g)
    s = ar(p, g)
    q = lam("k", p, ap("k", e))
    h = lam("t", H, ap("t", e, e))
    inp = lam("z", e, h)
    ok = ap("x", inp)
    extra = ap(ok, I)
    under([], tree)(q, s)
    use = under([("x", s)], tree)
    use(ok, g)
    use(extra, e)
    r = Supply(raw(p), (e,))
    simple = raw(ok, ("x",))
    t = raw(extra, ("x",))
    assert r.tr(simple) == raw(h) and not redexes(r.tr(simple))
    assert r.tr(t) == raw(ap(h, I))
    assert r.tr(develop(t)) not in cone(develop(r.tr(t)))
    # The failed development comparison does not prevent an R response.
    assert all(tree((), u)[0] == e for u in cone(replace(t, 0, r.q)))
    return dict(extra=len(cone(replace(t, 0, r.q))), comparison=False, sorted=True)


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(dict(dependent=delayed(), boundary=second()), sort_keys=True))
