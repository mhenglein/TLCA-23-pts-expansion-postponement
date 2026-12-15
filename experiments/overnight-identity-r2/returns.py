"""Small positive R trees and rank controls for §§12–14. No EP decision."""
from functools import cache
import json

from arguments import AX, RU, extend, identity, normal
from check import S, P, ap, ar, head, lam, lift, one_step, pi, raw, replace


@cache
def closed(t, depth=0):
    if isinstance(t, int):
        return t < depth
    if isinstance(t, str):
        return True
    k, a, b = t
    return closed(a, depth) and closed(b, depth + (k != "app"))


@cache
def redexes(t):
    if not isinstance(t, tuple):
        return 0
    k, a, b = t
    return (int(k == "app" and isinstance(a, tuple) and a[0] == "lam")
            + redexes(a) + redexes(b))


@cache
def develop(t):
    if not isinstance(t, tuple):
        return t
    k, a, b = t
    if k == "app" and isinstance(a, tuple) and a[0] == "lam":
        return replace(develop(a[2]), 0, develop(b))
    return k, develop(a), develop(b)


def weak_step(t):
    if not isinstance(t, tuple) or t[0] != "app":
        return None
    _, f, a = t
    if isinstance(f, tuple) and f[0] == "lam":
        return replace(f[2], 0, a)
    w = weak_step(f)
    return None if w is None else ap(w, a)


def weak_reaches(t, u):
    """Check a particular path, including a possible non-normal stopping point."""
    for _ in range(80):
        if t == u:
            return True
        t = weak_step(t)
        if t is None:
            return False
    raise RuntimeError("bounded head path inconclusive")


def make_checker(prune=True, other_output=None):
    """Return a selected R type and rank. Only normalizing examples here."""
    @cache
    def tree(g, t):
        if isinstance(t, int):
            assert 0 <= t < len(g)
            return g[t], 0
        if isinstance(t, str):
            assert (t, t) in AX
            return t, 0
        kind, x, y = t
        a, r = tree(g, x)
        if kind == "app":
            d = head(a)
            assert isinstance(d, tuple) and d[0] == "pi"
            v, h = tree(g, y)
            # Reduce only the two domain assignments to the common normal form.
            assert normal(d[1]) == normal(v)
            return replace(d[2], 0, y), max(r, h)
        gg = extend(g, x)
        b, h = tree(gg, y)
        if kind == "pi":
            s = P if t == other_output else S
            assert (a, b, s) in RU
            return s, max(r, h)
        assert kind == "lam"
        q, j = tree(gg, b)
        assert (a, q, S) in RU
        typ = ("pi", x, b)
        # The full sorting proof above is required even at a pruned branch.
        if prune and closed(t) and not redexes(t):
            if g:
                bare, cost = tree((), t)
                assert bare == typ
                return bare, cost
            return typ, max(r, h)
        return typ, max(r, h, j + int(redexes(b) > 0))

    return tree


def under(ds, tree):
    g, ns = (), ()
    for x, t in ds:
        assert x not in ns
        tt = raw(t, ns)
        s, _ = tree(g, tt)
        assert s in {S, P}
        g, ns = extend(g, tt), (x,) + ns

    def check(m, expected=None):
        t, r = tree(g, raw(m, ns))
        if expected is not None:
            assert t == raw(expected, ns)
        return r

    return check


def bind(kind, ds, t):
    for v, a in reversed(ds):
        t = kind(v, a, t)
    return t


H = pi("X", S, ar("X", "X"))
I = lam("X", S, identity("X"))


def predicate(last):
    return pi("X", S, pi("F", ar("X", S), pi("x", "X", ap("F", last))))


J = predicate("x")
D0 = ar(J, J)
D = ar(J, predicate(ap(identity("X"), "x")))
A = identity(J)


def machine(ds, e, actuals, n):
    padded = [(f"_pad{i}", S) for i in range(n)] + ds
    k = bind(pi, padded, S)
    b = bind(lam, padded, e)
    r = lam("z", k, ap("z", *([S] * n + actuals)))
    g = lam("_p", H, ap("_p", ar(k, S), r, b))
    return ap(g, I)


def stopped(n):
    # A positive analogue of the stopped branch, with incompatible directions.
    # q2 cannot be given the expanded assignment by reducing its own type.
    t = ar(S, S)
    c = pi("w", t, ap("w", S))
    y = ap("w", ap("w", S))
    q1 = identity(S)
    q2 = lam("f", c, ap("f", q1))
    xs = [("w", t), ("r", ar(c, y))]
    qs = [q1, q2]
    e = pi("x", c, pi("j", ar(y, S), ap("j", ap("r", "x"))))
    m = machine(xs, e, qs, n)
    call = machine(xs, e, ["w", "r"], n)
    v = ap(bind(lam, xs, ar(S, call)), *qs)
    w = ap(bind(lam, xs, ar(S, e)), *qs)
    t1 = raw(ar(c, ap(q1, S)))
    t2 = raw(ar(c, ap(q1, ap(q1, S))))
    assert one_step(t2, t1) and redexes(t1) == 1
    assert redexes(develop(t1)) == 0 and t2 not in (t1, develop(t1))
    assert make_checker()((), raw(q2)) == (t1, 0)
    assert make_checker(False)((), raw(q2)) == (t1, 1)
    assert weak_reaches(raw(call, ("r", "w")), raw(e, ("r", "w")))
    return v, w, m


def finished(n):
    # Normal representation of the single nonnormal declaration D.
    t = ar(H, H)
    q = identity(H)
    named = ar(J, predicate(ap("w", I, "X", "x")))
    assert not redexes(raw(named, ("w",)))
    assert replace(raw(named, ("w",)), 0, raw(q)) != raw(D)
    actual = replace(raw(named, ("w",)), 0, raw(q))
    assert one_step(develop(actual), raw(D))
    xs = [("w", t), ("h", named)]

    def b(tpe):
        return pi("j", ar(tpe, S), ap("j", "h"))

    e = b(named)
    m = machine(xs, e, [q, A], n)
    call = machine(xs, e, [q, "h"], n)
    v = ap(lam("h", D, ar(S, call)), A)
    w = ap(lam("h", D, ar(S, b(D))), A)
    specialized = replace(raw(e, ("h", "w")), 1, raw(q))
    assert weak_reaches(raw(call, ("h",)), specialized)
    assert one_step(develop(specialized), raw(b(D), ("h",)))
    assert one_step(raw(D), raw(D0))
    return v, w, m


def sample(data, n):
    v, w, m = data(n)
    tree = make_checker()
    assert tree((), raw(v)) == tree((), raw(m)) == (S, 0)
    assert tree((), raw(w))[0] == S
    assert head(raw(v)) == raw(ar(S, m))
    assert redexes(raw(m)) == 1 and closed(raw(m))
    assert normal(raw(v)) == normal(raw(w))
    # Check each requested complete development before looking at the probes.
    current = raw(m)
    for _ in range(n + 5):
        assert tree((), current) == (S, 0)
        current = develop(current)

    simple = lam("d", S, ap("v", S))
    ranks = [under([("v", v)], tree)(simple, ar(S, m))]
    under([("v", w)], tree)(simple)
    ds = [("y", w), ("k", ar(ar(S, m), S))]

    def b(z):
        return ap("k", lam("d", S, ap(z, S)))

    direct = ap(lam("z", v, b("z")), "y")
    assert one_step(raw(direct, ("k", "y")), raw(b("y"), ("k", "y")))
    assert redexes(raw(b("y"), ("k", "y"))) == 0
    ranks.append(under(ds, tree)(direct, S))
    under(ds, tree)(b("y"), S)

    def outer(u):
        return ap(lam("u", v, ar(S, b(u))), "y")

    before, after = outer(ap(identity(v), "u")), outer("u")
    assert one_step(raw(before, ("k", "y")), raw(after, ("k", "y")))
    assert head(raw(after, ("k", "y"))) == raw(ar(S, b("y")), ("k", "y"))
    ranks.append(under(ds + [("v", before)], tree)(simple))
    under(ds + [("v", after)], tree)(simple)

    f = lam("z", v, ar(S, b("z")))

    def probe(h):
        return lam("s", J, lam("d", S, ap(h, "s", v, f, "y", S)))

    ranks.append(under(ds + [("h", D)], tree)(probe("h")))
    under(ds + [("h", D0)], tree)(probe("h"))
    under(ds, tree)(probe(A))
    assert ranks == [1, 1, 2, 2]
    return dict(pads=n, ranks=ranks, through=n + 4, judgments=tree.cache_info().currsize)


def run():
    if not __debug__:
        raise RuntimeError("run without -O")
    # A literal second output at the recovered B. Reuse that choice under λ.
    b = ar(S, S)
    f = lam("d", S, identity(S))
    other = make_checker(other_output=raw(b))
    assert other((), raw(b)) == (P, 0)
    assert other((), raw(f)) == (raw(ar(S, b)), 0)
    # Negative control. A product application is not typable by these rules.
    try:
        other((), raw(ap(b, S)))
    except AssertionError:
        pass
    else:
        raise AssertionError("accepted a product as a function")
    print(json.dumps({d.__name__: [sample(d, n) for n in (0, 7)]
                      for d in (stopped, finished)}, sort_keys=True))


if __name__ == "__main__":
    run()
