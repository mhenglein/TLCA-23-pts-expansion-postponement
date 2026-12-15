"""§58. An application in function position and a raw store control."""
from functools import cache
import json

from arguments import context, extend, identity
from boundary import steps
from check import S as e, ap, ar, check, lam, pi, raw, replace
from returns import A, D, D0, H, I, under
from selector import cone, tree
from signed import label
from views import hidden


@cache
def literal(g, t):
    """Use only the common rules. No type computation, even weak head."""
    if t == e:
        return e
    if isinstance(t, int):
        return g[t]
    k, x, y = t
    a = literal(g, x)
    if k == "app":
        assert a[0] == "pi" and literal(g, y) == a[1]
        return replace(a[2], 0, y)
    assert a == e
    nxt = extend(g, x)
    b = literal(nxt, y)
    if k == "pi":
        assert b == e
        return e
    assert k == "lam" and literal(nxt, b) == e
    return ("pi", x, b)


def parity(d):
    g = label(d)
    return g.shortest(g.lo), g.shortest(g.hi)


def extra():
    g = lam("p", H, ap("p", H, "p", e, e))
    t = ap(g, I)
    assert literal((), raw(t)) == e
    states = cone(raw(t))
    assert all(tree((), m)[0] == e for m in states)
    assert {m for m in states if not steps(m)} == {e}
    return dict(states=len(states), graphs=parity(check(t)[1]))


def discard():
    # Raw only. The binder annotations do not type the two self-applications.
    delta = ("lam", e, ap(0, 0), e)
    caller = ("lam", e, e, ap(0, 0))
    term = ap(caller, delta)
    assert not any(parity(term))
    # Discarding the calling store immediately gives e. Keeping it through
    # substitution would put a self-replicating redex in the discarded part.
    assert replace(caller[2], 0, delta) == e
    stored = replace(caller[3], 0, delta)
    assert stored == ap(delta, delta) == replace(delta[2], 0, delta)
    return parity(term)


def before():
    # Freeze the tower by a variable o:e. Exercise both retained domains.
    # The graph with the actual, independently checked tower is in views.py.
    ident = identity(e)
    seen = set()
    ctx, ns = context([("o", e)])
    for c in (D, D0):
        assert raw(D0) in cone(raw(c))
        for old in (False, True):
            leaf = ap(lam("j", D0, ap(lam("t", e, "x"), e)), "p")
            l = ar("o", leaf)
            q = ar(l, leaf)
            x, y = ar(l, q), ar(ap(ident, l), ap(ident, q))
            f = lam("x", e, pi("k", ar(ar(x, y), e), ap("k", identity(x))))
            ret = pi("w", e, ap(f, ap(ident, "w") if old else "w"))
            call = ap(lam("p", c, ret), A)
            under([("o", e)], tree)(call, e)
            # Before contraction and after contracting only the outer redex.
            m = raw(call, ns)
            n = replace(m[1][2], 0, m[2])
            assert n in steps(m) and tree(ctx, n)[0] == e
            seen.update([m, n])
    return len(seen)


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(dict(extra=extra(), discard=discard(), before=before(),
                          tower=hidden()), sort_keys=True))
