"""Route A. Does one head step force another sorting in a smaller R proof?"""
from collections import Counter
from itertools import product
import json

from audit import Literal, ref
from beta import head, head_step, inst, lift
from checker import Batch, relations
from loops import S as E, app, arr, lam, loop, pi, x, y, z

Q, R = ('s', 1), ('s', 2)
CTX = (pi(E, x),)                 # h : ΠT:e.T
BASE = {(0, 0), (2, 2), (0, 0, 0), (0, 0, 1), (2, 1, 0)}


def code(facts):
    return sum(1 << relations(3).index(r) for r in facts)


def call(v, a):
    # (λz:V. Πk:((r→V)→e). k (λd:r.z)) a
    k = arr(arr(R, v), E)
    t = app(x, lam(R, z))
    return app(lam(v, pi(lift(k), t)), a)


def next_pair(u, v):
    a = app(x, u)                 # h U
    left = call(v, a)
    k = arr(arr(R, v), E)
    right = pi(k, app(lam(lift(v), app(y, lam(R, y))), lift(a)))
    j = pi(k, app(x, lam(R, lift(a, 2))))
    for subst in (inst, ref['beta']):
        assert subst(left[1][2], a) == j
        assert subst(right[2][1][2], right[2][2]) == j[2]
    return left, right, j


def check_pair(b, u, v):
    assert b.sorts(CTX, u).types.get(0) == b.all
    assert b.sorts(CTX, v).types.get(0) == b.all
    assert b.sorts(CTX, v).types.get(1) == b.all
    # The actual is h U. An R typing at V would require U ↠ V.
    # Only a join of U,V is needed to apply the abstraction.
    assert b.agree(u, v)


def literal_controls():
    # Independent enumeration with full compatible reduction, no head pruning.
    t = Literal(3, code(BASE))
    u, v = app(lam(E, x), arr(E, E)), arr(E, E)
    n = 0
    for i in range(2):
        nxt, alt, j = next_pair(u, v)
        assert t.types(CTX, nxt) == {E} and t.types(CTX, alt) == {E, Q}
        assert t.types(CTX, j) == {E, Q}
        assert t.ep(CTX, j, E)
        assert t.ep(CTX, j, Q)
        assert alt not in ref['closure'](nxt) and nxt not in ref['closure'](alt)
        assert (v in t.types(CTX, app(x, u))) == (i == 0)
        n += 1
        u, v = nxt, alt
    # Erasure can remove a product, copying can admit a new formation.
    atom = arr(E, E)
    assert head_step(app(lam(E, E), atom)) == E
    dup = app(lam(E, arr(x, x)), atom)
    assert head_step(dup) == arr(atom, atom)
    assert t.types((), dup) == {E} and t.types((), head_step(dup)) == {E, Q}
    # A neutral X:e cannot be used in the same way, even with h X:X.
    assert not t.types((E,) + CTX, lam(R, app(z, y)))
    alt = Literal(3, code(BASE | {(2, 0, 0)}))
    assert alt.types((E,) + CTX, lam(R, app(z, y))) == {arr(R, x)}
    assert alt.types((E,) + CTX, x) == {E}
    # Exact assignment can fail at the surviving lambda.
    a = app(lam(E, x), E)
    pre, post, ty = app(lam(a, lam(E, y)), x), lam(E, y), arr(E, a)
    assert ty in t.types((E,), pre) and ty not in t.types((E,), post)
    assert t.ep((E,), post, ty)
    return n


def demand(t, h=0):
    # Follow only the entire first product. Keep k, d in scope in the answer.
    p = head(t)
    if p[0] != 'pi':
        return None
    arg = p[2]
    if arg[:2] != ('@', x) or arg[2][:2] != ('lam', R):
        return None
    body = arg[2][2]
    return body[2] if body[:2] == ('@', ('v', h+2)) else None


def substitutions():
    # Both exclusions in the reflection argument matter, already for one move.
    b = Batch(3, [code(BASE)], cap=8)
    v = arr(E, E)
    u = app(lam(E, x), v)
    a = app(x, u)
    pre, _, j = next_pair(u, v)
    opened = pre[1][2]                 # under z:V
    assert b.ep((v,) + CTX, opened, E).yes
    assert b.ep(CTX, a, v).yes and b.ep(CTX, j, E).yes
    assert head(opened) == opened and opened[2][2][2] == z
    assert inst(opened, a) == j         # h U came from the image
    g = arr(E, E)
    f = app(lam(g, x), lam(E, lift(j)))
    opaque = app(x, E)
    assert b.ep((g,) + CTX, opaque, E).yes and b.ep(CTX, f, g).yes
    assert head(opaque) == opaque and head(inst(opaque, f)) == j
    # The second example exposes the product only after inspecting f.
    # The third places the whole untyped demand in an *erased* argument.
    bad = lam(R, app(z, y))             # h X under d:r, X:e, h:H
    erased = app(lam(E, lift(v)), bad)
    assert head(erased) == v and b.ep((E,) + CTX, erased, E).no
    # A whole product may arrive as an image of type e, but the fresh k
    # cannot be its head. Counting a nested match would give a false move.
    raw = arr(E, x)
    inserted = inst(raw, j)
    assert b.ep((E,) + CTX, raw, E).yes and b.ep(CTX, inserted, E).yes
    assert demand(inserted) is None and demand(inserted[2], 1) == lift(u, 3)
    # h e has type e. Its argument, however, cannot expose a product.
    assert b.ep(CTX, app(x, E), E).yes and demand(E) is None
    return 5


def cyclic():
    # Look for an open generator X ↦ Πk:((r→X)→e). k (λd:r.h X).
    # Toggle all product rules starting at (r,e), (q,e), (e,r) or (r,r).
    extra = [(i, j, a) for i, j in ((2, 0), (1, 0), (0, 2), (2, 2))
             for a in range(3)]
    codes = tuple(code(BASE | {r for r, use in zip(extra, mask) if use})
                  for mask in product((0, 1), repeat=len(extra)))
    b = Batch(3, codes, cap=10, queries=6000)
    assert b.valid(CTX) == (b.all, 0)
    frame = pi(arr(arr(R, x), E), app(x, lam(R, app(('v', 3), z))))
    g = lam(E, frame)
    d = b.ep(CTX, g, arr(E, E))
    assert not d.unknown
    expected = strict = 0
    for i, c in enumerate(codes):
        rules = Literal(3, c).ru
        if all((2, 0, s) not in rules for s in range(3)):
            strict |= 1 << i
        # Directly choose the three products from the inside out.
        if any((2, 0, s) in rules and (s, 0, t) in rules and (t, 0, 0) in rules
               for s, t in product(range(3), repeat=2)):
            expected |= 1 << i
    assert d.yes == expected and not d.yes & strict
    for n in range(2):
        raw = loop(frame, index=n)
        result = b.ep(CTX, raw, E)
        assert result.yes == expected and not result.unknown
        step = raw
        for _ in range(6+2*n):
            alt = head_step(step, ref['beta'])
            step = head_step(step)
            assert step == alt
        assert step == inst(frame, loop(frame, index=n+1))
        assert demand(raw) == lift(loop(frame, index=n+1), 2)
        # Every positive generator already exposes an R:q product.
        assert b.ep(CTX, step, Q).yes & expected == expected
    return dict(tables=len(codes), operators=expected.bit_count(),
                strict=strict.bit_count(), strict_hits=(d.yes & strict).bit_count())


def run_pairs():
    # Compare a blind bounded traversal with a directed witness for the same
    # terms. The witness uses one earlier proof at each transition.
    stats = Counter()
    for mode in ('finite', 'loop'):
        if mode == 'finite':
            u, v = app(lam(E, x), arr(E, E)), arr(E, E)
            depth = 4
        else:
            w = loop(arr(E, x))
            u, v = arr(E, w), arr(app(lam(E, E), E), w)
            for _ in range(6):
                u = app(lam(E, x), u)
            depth = 2
        assert head(u) == arr(E, v[2])
        b = Batch(3, [code(BASE)], cap=2, queries=9000)
        assert b.valid(CTX) == (1, 0)
        certified = head(u)
        assert b.ep(CTX, certified, Q).yes
        for _ in range(depth):
            check_pair(b, u, v)
            # Independent replay of the reduction of the assignment of h U.
            answer = u
            while answer[0] == '@':
                answer = head_step(answer, ref['beta'])
                assert answer is not None
            assert answer == certified and b.agree(answer, v)
            assert b.infer(CTX, app(x, u)).types[u] == 1
            before, alt, j = next_pair(u, v)
            assert head(before) == j and demand(before) == lift(u, 2)
            assert demand(alt) is None
            # The domain of k accepts the introduction at r → answer.
            assert j[1] == arr(arr(R, v), E)
            assert b.agree(j[1][1], arr(R, answer))
            assert j[2] == app(x, lam(R, app(('v', 2), lift(u, 2))))
            # (r,q,e) for the lambda and (e,e,q) for the whole product.
            certified = j
            check_pair(b, before, alt)
            result = b.ep(CTX, j, E)
            assert not result.no and result == b.ep(CTX, j, Q)
            stats[mode + ('_yes' if result.yes else '_unknown')] += 1
            u, v = before, alt
    return dict(stats)


if __name__ == '__main__':
    print(json.dumps(dict(literal=literal_controls(), boundaries=substitutions(),
                          cyclic=cyclic(), pairs=run_pairs()),
                     sort_keys=True))
