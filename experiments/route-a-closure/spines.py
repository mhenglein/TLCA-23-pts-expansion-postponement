"""Try to break scope descent and the free-variable test on forced returns."""
from collections import Counter
from itertools import product
import json

from audit import Literal, ref
from beta import inst, lift
from checker import Batch, relations
from challenge import raw as terms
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


def outside(n, fresh=False):
    # Each next y binder comes from outside the product that contains it.
    wrap = pi(app(x, E) if fresh else E, ('v', 2))
    end = arr(E, E)
    put = lam(end, lam(E, app(y, pi(H, marker(wrap, app(x, wrap))))))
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
    sites, outputs, ages = [], [], []
    for i in range(n+1):
        depth = len(decl)
        p, tick = expose(c, tick)
        raw = read(p, depth)
        assert raw == spine(t, inst) == spine(t, ref['beta'])
        ctx = tuple(read(decl[k], k) for k in reversed(range(depth)))
        assert batch.ep(ctx, raw, E).yes and batch.ep(ctx, raw, Q).yes
        if i == n:
            assert raw in (U, pi(E, U), pi(app(('v', 2), E), U), pi(arr(E, E), app(x, E)))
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
        if args:
            assert t == pieces[1]
            sites.append(d)
            outputs.append((necessary if exhaustive else free)(t, depth))
            ages.append(max((born[j] for j in free(t, depth)), default=-1))
        stats['arity_' + str(len(args))] += 1
        rows.append((h, born[h], scope.get(h), depth, pieces, t))

    # In these controls every nonempty call projects its first argument.
    # Track only runs consisting entirely of projections.
    if len(outputs) == n:
        for end in range(1, n+1):
            alive = [k for k in range(end) if min(ages[k:end]) >= k]
            for ix, k in enumerate(alive):
                first = sites[k]
                for l in alive[ix+1:]:
                    later = sites[l]
                    if later.height() < first.height():
                        stats['older_image'] += 1
                        break
                    assert later.address.startswith(first.address) and later.address != first.address
                    stats['nested_lambda'] += 1
        for i, (h, _, _, _, _, _) in enumerate(rows):
            for j in range(max(0, born[h]), i):
                # A later use forces h to persist continuously after birth.
                assert h in outputs[j]
                stats['retained'] += 1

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


def independent_inputs():
    # C is open under p, x_1,...,x_m. Keep one group fixed at a time.
    # Some actuals still use p. They must not be repeatedly substituted.
    counts = Counter()
    const, ident = lam(E, U), lam(E, x)
    assert spine(inst(app(x, E), const)) == U
    assert spine(app(x, E))[0] == '@'
    stuck = app(y, x)
    assert spine(inst(stuck, ident, 1)) == x
    assert spine(inst(stuck, U))[0] == '@'
    assert spine(inst(inst(stuck, U), ident)) == U
    assert spine(stuck)[0] == '@'
    for m in (1, 2, 3):
        for size in (1, 3, 5, 7):
            for c in terms(size, m+1):
                counts['symbolic'] += 1
                for fn, arg in ((ident, U), (const, const), (ident, arr(E, x))):
                    actual = c
                    for i in reversed(range(m)):
                        actual = inst(actual, lift(arg if i == 0 else U, i))
                    if spine(actual, inst)[0] != 'pi':
                        continue
                    given = spine(inst(c, fn, m))
                    if given[0] == 'pi':
                        assert spine(c)[0] == 'pi'
                        counts['two_products'] += 1
                    elif given[0] == 'v' and given[1] < m:
                        assert spine(c) == given
                        counts['projection'] += 1
    return counts


def partial_heads(b):
    # y takes k parameters, then A:e and a predicate on A. It returns A.
    # p receives y applied to just the k parameters. t is bound afterwards.
    stats = Counter()
    a = arr(E, x)
    p = pi(E, pi(arr(x, E), y))
    call = app(y, a, lam(a, E))
    layer = pi(E, marker(a, call))
    origin = layer[2][2][2]
    assert spine(origin[2][1][2]) == lift(a, 2)

    def many(k, ty):
        for _ in range(k):
            ty = arr(E, ty)
        return ty

    for k, delay, hide in product(range(5), (False, True), (False, True)):
        result = app(lam(E, x), y) if delay else y
        decl = many(k, pi(E, pi(arr(x, E), result)))
        source = app(lam(E, p), E) if hide else p
        term = app(lam(source, layer), app(x, *([E]*k)))
        b.clear()
        ctx = (decl,)
        assert b.ep(ctx, term, E).yes
        c, tick = expose(Closure(term), 0)
        out = read(c, 1)
        assert out == spine(term, inst) == spine(term)
        assert b.ep(ctx, out, E).yes and b.ep(ctx, out, Q).yes
        d = c.child(2, 1).child(2, 2).child(2)
        assert d.term == origin and d.height() == tick
        t = lookup(d.child(2, 3))[0]
        args = []
        while t.term[0] == '@':
            args.append(t.child(2))
            t = lookup(t.child(1))[0]
        assert len(args) == k+2 and read(t, 4) == ('v', 3)
        assert free(read(args[1], 4), 4) == {1}
        # The literal closure and each earlier reduction of the declaration
        # must give the same first product.
        for ty in ref['closure'](decl):
            computed = ty
            for arg in reversed(args):
                q = spine(computed)
                assert q[0] == 'pi'
                computed = ref['beta'](q[2], read(arg, 4))
            assert spine(computed) == read(args[1], 4)
            stats['partial_returns'] += 1
        stats['partial_calls'] += 1
    return stats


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
        fresh = replay(outside(n, True), n, b)
        assert fresh['older_image'] == n*(n-1)//2
        stats.update(fresh)
    for heads in ((0,)*7, range(7)):
        row = replay(chain(heads, (0,)*8), 7, b)
        assert row['same' if heads[1] == 0 else 'newer'] == 6
        stats.update(row)
    # Use a new head after a delay. Some calls pass no current binder.
    for heads in ((0, 0, 1, 1, 3, 3, 5), (0, 0, 0, 1, 1, 1, 4)):
        stats.update(replay(chain(heads, (0,)*8), 7, b))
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
    stats.update(independent_inputs())
    stats.update(partial_heads(b))
    boundary(literal)
    stats.update(guards())
    return dict(stats)


if __name__ == '__main__':
    print(json.dumps(run(), sort_keys=True))
