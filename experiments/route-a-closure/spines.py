"""Try to break scope descent and the free-variable test on forced returns."""
from collections import Counter
from itertools import product
import json

from audit import Literal, ref
from beta import inst, lift
from checker import Batch, relations
from functions import spine
from loops import S as E, app, arr, lam, pi, x, y
from specialize import Binding, Closure, expose, lookup, read, trial
from transition import BASE, CTX, Q, R, code

H, U = CTX[0], arr(E, E)
TYPES = (H, pi(E, pi(E, y)), pi(E, pi(arr(x, E), y)), app(lam(E, H), E))


def marker(v, body):
    return pi(arr(arr(R, v), E), app(x, lam(R, lift(body, 2))))


def chain(heads, kinds, delay=False):
    # h and one fresh variable per step in lexical order. The marker adds k,d.
    v = U
    for j in reversed(range(len(heads))):
        i = heads[j]
        op = ('v', j + 1 - i)
        a = app(lam(E, x), v) if delay else v
        # The second argument can mention a new variable which gets erased.
        dummy = app(x, E, *((), (E,), (lam(E, E),), ())[kinds[j+1]])
        extras = ((), (dummy,), (lam(v, E),), ())[kinds[i]]
        v = pi(TYPES[kinds[j+1]], marker(v, app(op, a, *extras)))
    return v


def outside(n):
    # Each next y binder comes from outside the product that contains it.
    wrap = pi(E, y)
    end = arr(E, E)
    put = lam(end, lam(E, app(y, pi(H, marker(lift(wrap), app(x, lift(wrap)))))))
    t = lam(E, x)
    for _ in range(n):
        t = app(x, t)
    return app(lam(arr(end, end), t), put, U)


def free(t, depth):
    if t[0] == 'v':
        return {depth - 1 - t[1]}
    if t[0] == 's':
        return set()
    if t[0] == '@':
        return free(t[1], depth) | free(t[2], depth)
    return free(t[1], depth) | (free(t[2], depth + 1) - {depth})


def necessary(t, depth):
    return set.intersection(*(free(u, depth) for u in ref['closure'](t)))


def replay(t, n, batch, exhaustive=True):
    # Test the subfamily with a telescope followed by k (λd:r.y a...).
    batch.clear()
    assert batch.ep(CTX, t, E).yes
    decl = [Closure(H, (), 'h')]
    born = [-1]
    c, tick, rows, stats = Closure(t), 0, [], Counter()
    for i in range(n+1):
        depth = len(decl)
        p, tick = expose(c, tick)
        raw = read(p, depth)
        assert raw == spine(t, inst) == spine(t, ref['beta'])
        ctx = tuple(read(decl[k], k) for k in reversed(range(depth)))
        assert batch.ep(ctx, raw, E).yes and batch.ep(ctx, raw, Q).yes
        if i == n:
            assert raw in (U, pi(E, U), pi(arr(E, E), app(x, E)))
            break
        scope, site = {}, p
        while p.term[0] == 'pi':
            level = len(decl)
            scope[level] = site
            decl.append(p.child(1))
            born.append(i)
            p, moves = lookup(p.child(2, level))
            if moves:
                site = moves[-1].value
        assert p.term[0] == '@' and read(p.child(1), len(decl)) == x
        d = lookup(p.child(2))[0]
        assert d.term[0] == 'lam' and read(d.child(1), len(decl)) == R
        call = lookup(d.child(2, len(decl)))[0]
        decl.append(d.child(1))
        born.append(i)
        depth = len(decl)
        args = []
        while call.term[0] == '@':
            args.append(call.child(2))
            call = lookup(call.child(1))[0]
        assert call.term[0] == 'v'
        h = call.env[call.term[1]]
        assert h != depth - 1
        c = decl[h]
        t = read(c, depth)
        pieces = [t]
        for a in reversed(args):
            t = spine(t, ref['beta'])
            q, tick = expose(c, tick)
            assert t == read(q, depth)
            pieces.append(read(a, depth))
            t = ref['beta'](t[2], pieces[-1])
            tick += 1
            c = q.child(2, Binding(a, None, q.child(1), tick))
            assert t == read(c, depth)
        stats['arity_' + str(len(args))] += 1
        rows.append((h, born[h], scope.get(h), depth, pieces, t))

    # Test cuts in every finite prefix. Compare the source sites of cuts
    # up to the first later cut of smaller height.
    for end in range(1, len(rows)+1):
        cuts = [k for k in range(end) if all(row[1] >= k for row in rows[k:end])]
        for ix, k in enumerate(cuts):
            start = rows[k][2]
            for l in cuts[ix+1:]:
                later = rows[l][2]
                if later.height() < start.height():
                    stats['lower'] += 1
                    break
                assert later.address.startswith(start.address) and later.address != start.address
                stats['inside'] += 1
    for i, (h, _, _, depth, pieces, t) in enumerate(rows):
        j = next((row[0] for row in rows[i+1:] if row[0] < depth), None)
        if j is None:
            continue
        support = necessary if exhaustive else free
        assert j in support(t, depth)
        assert any(j in support(u, depth) for u in pieces)
        if j >= h:
            assert j not in free(pieces[0], depth)
            assert any(j in support(a, depth) for a in pieces[1:])
        stats['same' if j == h else 'newer' if j > h else 'older'] += 1
        stats['full' if exhaustive else 'raw'] += 1
    stats['runs'] += 1
    stats['moves'] += n
    return stats


def boundary(lit):
    # h:H, f:e→e, t:e. An old identity can return an argument using t.
    ctx = E, U, H
    a = arr(E, x)
    send = app(y, a)
    call = app(('v', 2), send)
    assert lit.types(ctx, call) == {send}
    assert not lit.types(ctx, lam(R, lift(call)))
    for subst in (inst, ref['beta']):
        given = subst(lam(E, call), lam(E, x))[2]
        assert spine(given[2]) == a and free(a, 2) == {1}
        assert lit.ep((E, H), lam(R, lift(given)), arr(R, arr(E, x)))
    # h:U, l:r. Open l does not reduce to r. It already has sort r.
    assert R not in ref['closure'](x)
    assert lit.ep((R, U), lam(x, ('v', 2)), arr(x, U))
    assert lit.ep((U,), lam(R, y), arr(R, U))


def guards():
    # L contracts to r. Besides r:r add r:p and a second terminal sort b.
    domain = app(lam(E, R), E)
    assert spine(domain) == R
    base = BASE | {(0, 2, 0), (3, 0), (2, 3), (0, 0, 4), (3, 4, 0)}

    def spec(facts):
        return Literal(5, sum(1 << relations(5).index(f) for f in facts))

    plain = (E,), lam(domain, y), arr(domain, E)
    bound = (x, Q), lam(domain, y), arr(domain, y)
    for flags in product((0, 1), repeat=4):
        options = [(2, 4, 0), (3, 1, 0), (3, 4, 3), (2, 1, 3)]
        facts = base | {f for f, ok in zip(options, flags) if ok}
        lit = spec(facts)
        assert lit.types((), domain) == {R, ('s', 3)}
        assert lit.ep((U,), lam(domain, y), arr(domain, U))
        assert not lit.ep(*plain) and not lit.ep(*bound)
        # Any one relaxation admits a non-product return.
        for extra, test in [((0, 1), plain), ((1, 0), bound), ((3, 0, 0), plain)]:
            assert spec(facts | {extra}).ep(*test)
    return {'tables': 16, 'relaxations': 48}


def run():
    b = Batch(3, [code(BASE)], cap=32, queries=90000)
    literal = Literal(3, code(BASE))
    stats = Counter()
    for n in (1, 2, 3):
        for h in product(*(range(j+2) for j in range(n))):
            for k, delay in product(range(4), (False, True)):
                kinds = (0,) + tuple((k+j) % 4 for j in range(n))
                t = chain(h, kinds, delay)
                stats.update(replay(t, n, b))
                if n <= 2:
                    assert literal.ep(CTX, t, E) and literal.ep(CTX, t, Q)
                    stats['literal'] += 1
        t = U
        for _ in range(n):
            t = pi(t, marker(lift(t), x))
        stats.update(replay(t, n, b))
    for n in range(2, 7):
        row = replay(outside(n), n, b)
        assert row['lower'] == n*(n-1)//2 and not row['inside']
        stats.update(row)
    for heads in ((0,)*7, range(7)):
        row = replay(chain(heads, (0,)*8), 7, b)
        assert row['same' if heads[1] == 0 else 'newer'] == 6
        stats.update(row)
    for modes in product(('bare', 'cast', 'direct', 'hidden'), repeat=3):
        stats.update(replay(trial(modes), 3, b, False))

    # Raw-only control. F F returns to itself via a newly bound y each time.
    f = lam(E, pi(H, marker(U, app(x, app(y, y)))))
    t = app(f, f)
    p = spine(t)
    assert p == spine(t, inst) == pi(H, marker(U, app(x, t)))
    b.clear()
    assert b.ep(CTX, t, E).no
    stats['raw_loop'] += 1
    boundary(literal)
    stats.update(guards())
    return dict(stats)


if __name__ == '__main__':
    print(json.dumps(run(), sort_keys=True))
