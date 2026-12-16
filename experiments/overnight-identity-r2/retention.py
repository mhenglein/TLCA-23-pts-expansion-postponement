"""Draft #137. Short reductions after supplying the identity, §§129–130.

Finite positive and syntax checks only. See the note for the general proof.
The enumerations here cover just the listed small examples. The large
three- and four-step witnesses each have a unique redex at each step.
"""
from functools import cache
import json

import paired
from fast import interface, path, three
from hidden import var
from paired import (abstract, app, arr, check, digest, e, lam, nfcheck, node,
                    nodes, normal, pi, plug, spine)

it, ident = interface()
# Reserve a fresh marker before creating further binders.
mark = paired.fresh
paired.fresh += 1
p = node("fresh", mark)


def id_at(ty):
    return node("lam", ty, var(0))


@cache
def choices(t, k, partial):
    """A singleton for the full map, or every choice of partial map."""
    tag, f, a = nodes[t]
    if t == p:
        return frozenset({ident})
    if tag not in ("pi", "lam", "app"):
        return frozenset({t})

    def recur(x):
        return choices(x, k, partial)

    out = set()
    if tag == "app" and k:
        h, args = spine(t)
        if h == p and len(args) == 1:
            out.update(id_at(z) for z in recur(a))
        if h == p and len(args) == 2 and k >= 2:
            out.update(recur(a))
        if h == p and len(args) == 3 and k >= 3:
            g = args[1]
            if g == p:
                out.update(id_at(z) for z in recur(a))
            if nodes[g][0] == "lam":
                b = nodes[g][2]
                out.update(plug(u, v) for u in recur(b) for v in recur(a))
    if partial or not out:
        out.update(node(tag, u, v) for u in recur(f) for v in recur(a))
    return frozenset(out)


def full(t, k):
    z, = choices(t, k, False)
    return z


@cache
def one(t):
    """All single contractions, independent of the prefix tests above."""
    tag, f, a = nodes[t]
    out = set()
    if tag in ("pi", "lam", "app"):
        if tag == "app" and nodes[f][0] == "lam":
            out.add(plug(nodes[f][2], a))
        out.update(node(tag, u, a) for u in one(f))
        out.update(node(tag, f, v) for v in one(a))
    return frozenset(out)


def reaches(t, u):
    frontier = {t}
    for _ in range(13):
        if u in frontier:
            return
        frontier = {s for r in frontier for s in one(r)}
    raise RuntimeError("no path found within bound, inconclusive")


def examples():
    fx = arr(e, e)
    x = app(p, e, e)
    return [
        x, app(p, it, p, e, e), app(p, fx, id_at(e), e),
        app(p, e, x), app(p, it, app(p, it, p), e, e),
        app(p, fx, app(p, fx, id_at(e)), e),
        pi(x, lambda y: pi(arr(x, e), lambda f: app(f, app(p, x, y)))),
        pi(x, lambda _: x),
        pi(x, lambda y: pi(arr(x, e), lambda f:
                          app(f, app(p, arr(x, x), id_at(x), y)))),
        app(p, fx, lam(e, lambda y: arr(y, y)), x),
        app(p, it, lam(e, lambda y: lam(y, lambda z: z)), e, x),
        pi(e, lambda y: app(p, fx, lam(e, lambda z: arr(z, y)), y)),
    ]


def small():
    terms = examples()
    counts = [0] * 4
    for t in terms:
        source = abstract(t, mark)
        g = node("lam", it, source)
        assert normal(g) == g and nfcheck((), g) == arr(it, e)
        frontier = {plug(source, ident)}
        for k in range(4):
            allowed = choices(t, k, True)
            assert frontier <= allowed
            assert full(t, k) in allowed
            for z in frontier:
                assert check((), z) == e
            for z in allowed:
                reaches(z, full(t, k))
            counts[k] += len(frontier)
            frontier = {s for r in frontier for s in one(r)}
    return counts


def substitution_cases():
    # A bare return, an exposed lambda, a duplicated argument, and erasure.
    fx = arr(e, e)
    x = var(0)
    use = app(p, e, e)
    pairs = [
        (app(x, e), p, it),
        (app(p, it, x, e), p, it),
        (app(p, fx, x, e), id_at(e), fx),
        (app(p, fx, lam(e, lambda y: arr(y, y)), x), use, e),
        (app(p, fx, lam(e, lambda _: e), x), use, e),
        (app(p, x, e), e, e),
    ]
    strict = 0
    for t, u, d in pairs:
        source = app(node("lam", d, t), u)
        assert plug(t, u) in one(source)
        for k in (1, 2, 3):
            left = plug(full(t, k), full(u, k))
            right = full(plug(t, u), k)
            strict += int(left != right)
            reaches(left, right)
            for s in one(source):
                reaches(full(source, k), full(s, k))
    assert strict
    # At the end of p I p e e the returned p itself takes e.
    bare = app(p, it, p, e)
    assert full(bare, 3) == id_at(e) and id_at(e) not in choices(bare, 2, True)
    # The outer call returns p e in two steps. The inner prefix takes one.
    # Firing the new redex at step four leaves the third partial map.
    nested = app(p, fx, app(p, e), e)
    typed = node("lam", it, abstract(nested, mark))
    assert nfcheck((), typed) == arr(it, e)
    assert full(nested, 3) == app(id_at(e), e)
    frontier = {full(nested, 0)}
    for _ in range(3):
        frontier = {s for r in frontier for s in one(r)}
    assert full(nested, 3) in frontier
    assert e not in choices(nested, 3, True)
    assert e in one(full(nested, 3))
    return strict


def four():
    w = three()
    large = arr(it, e)
    assert nfcheck((), id_at(large)) == arr(large, large)

    def rho():
        return lam(e, lambda u: lam(u, lambda y: lam(arr(u, e), lambda f:
                   app(f, app(p, arr(u, u), id_at(u), y)))))

    decl = pi(arr(w.base, e), lambda k: app(k, rho()))
    body = nodes[nodes[w.g][2]][2]
    assert body == nodes[normal(app(w.g, ident))][2]
    source = node("pi", abstract(decl, mark), body)
    g = node("lam", it, source)
    t3 = path(w.g, 3)
    t4 = path(g, 4)
    assert t4[3:] == t3[2:]
    m = plug(source, p)
    assert full(m, 2) == t4[3] and full(m, 3) == t4[4]
    assert full(plug(nodes[w.g][2], p), 2) == t3[3]

    x, y, a = w.x, w.y, w.a
    z = app(var(0), arr(x, x), id_at(x))
    assert check((it,), z) == arr(x, x)
    assert check((it,), app(z, a)) == x
    assert check((), a) == y == normal(x) and y != x
    return {"g4": digest(g).hex(), "endpoint": digest(t4[-1]).hex()}


if __name__ == "__main__":
    print(json.dumps({"layers": small(), "strict": substitution_cases(),
                      "four": four()}, indent=2))
