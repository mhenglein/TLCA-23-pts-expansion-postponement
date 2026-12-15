"""Try to confuse productive C018 stages, then split a loop across a typing rule."""
from collections import Counter
from functools import cache
from itertools import product
import json

from audit import Literal, ref
from beta import head, head_step, inst, lift, steps
from challenge import raw
from checker import Batch
from consumer import normal as finite_normal, ordinary
from loops import S as E, app, arr, frame, lam, loop, pi, x, y, z
from transition import BASE, Q, code

# The fifth template is the feedback equation E_e of C023.
BODIES = (arr(E, x), arr(x, E), arr(x, x), arr(x, arr(x, x)),
          pi(E, pi(x, arr(arr(y, z), E))), frame(x),
          arr(E, arr(E, x)), arr(arr(x, E), E))


@cache
def inline(body, i):
    # Contract the stored operator under the three handler lambdas and
    # i precompositions. The caller checks that this is one compatible step.
    def visit(h, k):
        if k:
            return lam(h[1], app(visit(h[2][1], k-1), h[2][2]))
        a, b = h[2], h[2][2]
        return lam(h[1], lam(a[1], lam(b[1], head_step(b[2]))))

    t = loop(body, index=i)
    return app(t[1][1], visit(t[1][2], i), t[2])


@cache
def normal(t):
    # Only for normalizing inputs, in particular the two operands separately.
    u = head(t)
    return u if len(u) == 2 else (u[0], normal(u[1]), normal(u[2]))


@cache
def replay(t):
    # Inside-out evaluation with the independent substitution from probe.py.
    if len(t) == 2:
        return t
    tag, a, b = t[0], replay(t[1]), replay(t[2])
    if tag == '@' and a[0] == 'lam':
        return replay(ref['beta'](a[2], b))
    return tag, a, b


def key(t):
    assert t[0] == '@'
    return normal(t[1]), normal(t[2])


def advance(t, n):
    for _ in range(n):
        u = head_step(t)
        assert u == head_step(t, ref['beta'])
        t = u
    return t


def residuals():
    # At every head prefix try *each* single compatible step instead.
    # Losing the hole, even by an internal redex, really loses stage identity.
    for i in range(3):
        erase = arr(E, app(lam(E, E), x))
        assert normal(inline(erase, i)) == normal(inline(arr(E, E), i)) == arr(E, E)
    keys, last = {}, {}
    edges = products = 0
    for body, i in product(BODIES, range(3)):
        wrapped = loop(body, i)
        t = inline(body, i)
        assert t in ref['steps'](wrapped)
        # The argument invariant is false before inlining.
        late = advance(wrapped, 5 + 2*i)
        assert late[0] == '@' and late[2][0] == '@'
        target = inst(body, inline(body, i+1))
        assert head_step(late)[0] == 'pi'
        assert target == ref['beta'](body, inline(body, i+1))
        pair = key(t)
        assert pair == (replay(t[1]), replay(t[2]))
        assert not any(ref['steps'](pair[0])) and not any(ref['steps'](pair[1]))
        assert last.setdefault(pair[1], i) == i
        assert keys.setdefault(pair, (body, i)) == (body, i)
        for _ in range(5 + 2*i):
            assert key(t) == pair
            for u in steps(t):
                edges += 1
                if u[0] == 'pi':
                    assert u == target
                    products += 1
                else:
                    assert key(u) == pair
            t = advance(t, 1)
        assert t == target
    return dict(edges=edges, products=products, stages=len(last), pairs=len(keys))


def comparisons(domain=False):
    # Four open atoms A0,A1,B0,B1 where A advances one arrow and B two.
    # All four look like the same endless sequence of arrows.
    def replace(t, vals, depth=0):
        if t[0] == 's' or (t[0] == 'v' and t[1] < depth):
            return t
        if t[0] == 'v':
            return lift(vals[t[1]-depth], depth)
        return (t[0], replace(t[1], vals, depth),
                replace(t[2], vals, depth+(t[0] != '@')))

    def arrow(t):
        return arr(t, E) if domain else arr(E, t)

    def cut(n):
        a, b = x, y
        for _ in range(1, n):
            a, b = arrow(a), arrow(arrow(b))
        return arrow(a), a, arrow(arrow(b)), b

    def observe(t, depth=0):
        if len(t) == 2:
            return 'tail' if t[0] == 'v' and t[1] >= depth else t
        tag, a, b = t
        left, right = observe(a, depth), observe(b, depth+(tag != '@'))
        shape = ('tail', E) if domain else (E, 'tail')
        if tag == 'pi' and (left, right) == shape:
            return 'tail'
        return tag, left, right

    exact, blind, forward, back = Counter(), Counter(), {}, {}
    for size in (1, 3, 5):
        for t in raw(size, 4):
            if ordinary((E,)*4, t) != E:
                continue
            # Two cuts and two independent reduction orders.
            u = finite_normal(replace(t, cut(1)))
            v = replace(replay(t), cut(3))
            assert forward.setdefault(u, v) == v and back.setdefault(v, u) == u
            assert u != inst(BODIES[4], u)
            exact[u] += 1
            blind[observe(u)] += 1

    def pairs(group):
        return sum(k*(k-1)//2 for k in group.values())
    if domain:
        # At depth three even the two names indexed 1 expose their products.
        # Edges represent possible applications to another variable of the set.
        graph = {u: u[1] for u in back if u[0] == 'pi' and u[1] in back}
        for start in graph:
            cur, seen = start, set()
            while cur in graph:
                assert cur not in seen
                seen.add(cur)
                cur = graph[cur]
        fake = sum(u[0] == 'pi' and observe(u) == observe(u[1]) for u in back)
        assert fake > 0
        return dict(classes=len(back), edges=len(graph), false_self=fake)
    assert pairs(blind) > pairs(exact) > 0
    return dict(terms=exact.total(), equal=pairs(exact), spurious=pairs(blind)-pairs(exact))


def controls():
    # A supplied product or lambda can actually enable a typed cycle.
    check = Literal(1, 3)
    h = pi(E, arr(x, E))
    k = pi(arr(E, E), arr(app(x, E), E))
    assert check.ep((h,), app(x, h, x), E)
    assert check.ep((k,), app(x, lam(E, k), x), E)
    return 2


def split():
    # All 2-sort tables with e:e and eee. Also try the three-sort gate.
    tables = [c for c in range(4096) if (c & 17) == 17]
    batches = [Batch(2, tables, cap=3), Batch(3, [code(BASE)], cap=3)]
    actual = broken = 0
    for body, i in product(BODIES, range(2)):
        t = inline(body, i)
        f, c = key(t)
        a = f[1]
        ty = arr(a, E)
        g = pi(ty, app(x, c))
        original = pi(arr(t, E), app(x, app(y, f)))
        assert normal(g) == g
        for b in batches:
            # Record a checked multi-step path on the two operands only.
            assert (replay(t[1]), replay(t[2])) == (f, c)
            for u, v in ((c, a), (f, ty), (g, E), (t, E)):
                assert b.ep((), u, v).yes == b.all
            b.record(t, app(f, c))
            assert b.ep((g,), original, E).yes == b.all
            actual += b.all.bit_count()
            if b.n == 3:
                assert b.ep((g,), original, Q).yes == b.all
            if body != arr(E, x):
                continue
            cut = x
            for _ in range(7):
                m = pi(arr(cut, E), app(x, app(z, f)))
                assert normal(m) == m
                assert b.ep((E, g), m, E).no == b.all
                broken += b.all.bit_count()
                cut = arr(E, cut)
    return dict(actual=actual, cuts=broken)


if __name__ == '__main__':
    print(json.dumps(dict(residuals=residuals(), comparisons=comparisons(),
                          domains=comparisons(domain=True), controls=controls(),
                          split=split()), sort_keys=True))
