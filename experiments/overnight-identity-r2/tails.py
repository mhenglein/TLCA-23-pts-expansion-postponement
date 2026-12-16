"""Finite checks of projection before supplying the probes. No EP search."""
import json

from arguments import extend, normal
from check import ap, ar, lam, lift, pi, replace
from forced import db, e, proof
from selector import cone


def uses(t, i):
    if isinstance(t, tuple):
        k, a, b = t
        return uses(a, i) or uses(b, i + (k != "app"))
    return t == i


def tails(t, depth):
    out = set()
    for u in cone(t):
        for _ in range(depth):
            if not isinstance(u, tuple) or u[0] != "pi":
                break
            u = u[2]
        else:
            out.add(u)
    return out


def calls(t, args):
    out = cone(t)
    for a in args:
        out = {v for u in out if isinstance(u, tuple) and u[0] == "pi"
               for v in cone(replace(u[2], 0, a))}
    return out


def check_projection():
    # Open index 0 is the slot. 1 marks its image. Work under products,
    # including reduction in their domains and inside a surviving branch.
    mark, slot = 1, 0
    w = ("lam", e, ap(2, 0))
    op = ("lam", e, e)
    both = ap(slot, slot)
    probes = (mark, w, ("lam", e, ap(2, 2)))
    erase = ap(op, both)
    copy = ap(("lam", e, ap(0, 0)), slot)
    leaves = [slot, both, copy, erase, ap(op, copy),
              ap(("lam", e, ap(op, ap(0, 0))), slot),
              ap(("lam", slot, e), both)]
    count = 0
    for leaf in leaves:
        t = leaf
        for depth in range(3):
            for a in probes:
                # Insert a in place of the free slot.
                x = replace(t, 0, a)
                # Here all unbound occurrences in t refer only to slot 0.
                observed = {u for u in tails(x, depth) if not uses(u, mark + depth)}
                expected = {u for u in tails(t, depth) if not uses(u, slot + depth)}
                assert observed == expected
                count += len(observed)
            t = ("pi", ap(op, slot), lift(t))
    return len(leaves) * 3 * len(probes), count


def check_call():
    def identity(a):
        return ap(lam("v", e, "v"), a)
    result = pi("w", e, identity("w"))
    old = db(pi("X", e, pi("y", identity("X"), result)))
    hidden = db(pi("X", e, ap(lam("A", e, pi("y", "A",
                          ap(lam("B", e, result), "A"))), "X")))
    ready = db(pi("X", e, pi("y", "X", result)))
    assert e in proof((), old) and e in proof((), hidden)
    assert normal(old) == normal(hidden) and old not in cone(hidden)
    assert ready in cone(hidden)
    target = db(result)
    assert target in tails(hidden, 2)
    assert target not in tails(normal(hidden), 2)
    # Positive R witnesses use probes c:e, d:c, then the actual list (I e,e).
    g = extend((), hidden)
    gg = extend(extend(g, e), 0)
    for a, b, env, h in ((1, 0, gg, 2), (db(identity(e)), e, g, 0)):
        assert target in calls(hidden, (a, b))
        assert any(target in cone(t) for t in proof(env, ap(h, a, b)))
    first = db(identity(e))
    assert first not in proof(g, e) and e in cone(first)
    test = ("lam", e, ap(1, first, e))
    assert ("pi", e, target) in proof(g, test)
    assert ("pi", e, target) in proof(extend((), old), test)
    return len(cone(hidden)), len(tails(hidden, 2))


def boundaries():
    # Put c:e in the context. Products consume a projected argument,
    # while lambdas consume an argument by ordinary beta reduction.
    ctx = extend((), e)
    a = db(lam("f", ar(e, e), ap("f", "z")), ("z",))
    k = db(lam("x", e, e))
    assert normal(a) == a and uses(a, 0)
    assert e in proof(ctx, ap(a, k)) and e in cone(ap(a, k))
    assert e not in cone(ap(1, k))
    domain_only = db(pi("u", "z", e), ("z",))
    assert e in proof(ctx, domain_only)
    assert e in tails(domain_only, 1) and not tails(1, 1)
    later = db(pi("f", ar(e, e), ap("f", "z")), ("z",))
    assert e in proof(ctx, later)
    assert all(uses(t, 1) for t in tails(later, 1))
    top = db(pi("X", e, "X"))
    ctx2 = extend(ctx, top)
    assert e in proof(ctx, top)
    assert e in calls(top, (later, k)) and not calls(top, (1, k))
    assert any(e in cone(t) for t in proof(ctx2, ap(0, lift(later), k)))
    return 3


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    print(json.dumps(dict(projection=check_projection(), hidden=check_call(),
                          controls=boundaries())))
