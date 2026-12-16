"""§§50–51. Swapping two inputs in one dependent selector. All examples sort."""
import json

from arguments import context, identity
from boundary import steps
from check import S as e, ap, ar, lam, pi, raw, replace
from returns import H, I, bind, develop, redexes, under, weak_step
from selector import Supply, cone, tree


def args(last):
    return [("T", e), ("z", "T"), ("u", last)]


def open_swap(delay, swap):
    z = args(H)
    p = bind(pi, z, e)
    s = ar(p, e)
    t = ap(identity(e), H) if delay else H
    images = [t, "h", I] if swap else [t, I, "h"]
    q = lam("k", p, ap("k", *images))
    base, src = [("h", H)], [("h", H), ("x", s)]
    ctx, names = context(base)
    source, ns = context(src)
    under(base, tree)(q, s)
    r = Supply(raw(p), tuple(raw(a, names) for a in images))
    assert r.q == raw(q, names)
    direct = ap("u", e, e)
    body = ap(lam("j", H, ap("j", e, e)), "u")
    first = ap("x", bind(lam, z, body))
    later = ap("x", bind(lam, z, direct))
    keep = ap("x", bind(lam, z, pi("f", ar("T", e), ap("f", "z"))))
    # The failure is hidden until a development exposes u at the head.
    t0 = raw(first, ns)
    t1 = raw(later, ns)
    assert develop(t0) == t1
    assert r.dev().tr(t1) in cone(develop(r.tr(t0)))
    assert (r.dev().tr(t1) in cone(develop(r.tr(t1)))) != swap
    assert r.tr(t1) == raw(ap(images[2], e, e), names)
    assert r.tr(raw(keep, ns)) == raw(pi("f", ar(t, e), ap("f", images[1])), names)
    states, checks = set(), 0
    for term in first, keep:
        tt = raw(term, ns)
        for m in cone(tt):
            assert tree(source, m)[0] == e
            assert r.tr(m) in cone(replace(m, 0, r.q))
            if not swap:
                assert r.dev().tr(develop(m)) in cone(develop(r.tr(m)))
                checks += 1
        states.update(cone(replace(tt, 0, r.q)))
    assert all(tree(ctx, v)[0] == e for v in states)
    return dict(delay=delay, swap=swap, states=len(states), comparisons=checks)


def closed_swap(swap):
    gtype = ar(H, e)
    d = ar(gtype, e)
    op, skip = lam("m", gtype, ap("m", I)), lam("m", gtype, e)
    z = args(d)
    p = bind(pi, z, e)
    tail = [skip, op] if swap else [op, skip]
    q = lam("k", p, ap("k", d, *tail))
    g = lam("t", H, ap("t", e, e))
    probe = bind(lam, z, ap("u", g))
    for m, ty in ((q, ar(p, e)), (probe, p), (g, gtype)):
        under([], tree)(m, ty)
        assert redexes(raw(m)) == 0
    t = raw(ap(q, probe))
    seen, v = {t}, t
    for _ in range(5):
        v = weak_step(v)
        assert v is not None
        seen.add(v)
    assert v == (raw(ap(g, I)) if swap else e)
    all_states = cone(t)
    assert all(tree((), u)[0] == e for u in all_states)
    assert seen <= all_states and {u for u in all_states if not steps(u)} == {e}
    return dict(swap=swap, states=len(all_states), reached_gi=swap)


if __name__ == "__main__":
    assert __debug__
    flags = False, True
    print(json.dumps(dict(open=[open_swap(d, s) for d in flags for s in flags],
                          closed=[closed_swap(s) for s in flags]), sort_keys=True))
