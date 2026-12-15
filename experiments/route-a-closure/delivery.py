"""Track product inputs across beta steps. See notes/route-a-delivery.md."""
from collections import Counter
from functools import cache
from itertools import count, product

from audit import Literal, ref
from beta import head, inst, lift
from checker import Batch
from loops import S, app, arr, lam, pi, x, y, z
from retention import CTX, chain, g, h, look, prepare, source


def erase(t):
    if len(t) == 2:
        return t
    op, a, b = t
    if op == 'lam':
        return lam(S, erase(b))
    if op == 'pi':
        return pi(erase(a), S)
    return app(erase(a), erase(b))


def label(t, ids):
    # Use the erased codomain to store a product identifier.
    if len(t) == 2:
        return t
    if t[0] == 'pi':
        return pi(label(t[1], ids), ('s', next(ids)))
    return t[0], label(t[1], ids), label(t[2], ids)


@cache
def size(t):
    return 0 if len(t) == 2 else int(t[0] == 'pi') + size(t[1]) + size(t[2])


def uses(t, d=0):
    if len(t) == 2:
        return int(t == ('v', d))
    return uses(t[1], d) + uses(t[2], d + (t[0] != '@'))


def rigid(t):
    p = head(t)
    while p[0] == '@':
        p = p[1]
    return p[0] in ('s', 'pi')


def edges(t):
    if len(t) == 2:
        return
    op, a, b = t
    if op == '@' and a[0] == 'lam':
        copies = max(0, uses(a[2])-1) * size(b)
        yield inst(a[2], b), copies, 0 if copies and rigid(b) else copies
    for u, copies, cost in edges(a):
        yield (op, u, b), copies, cost
    for u, copies, cost in edges(b):
        yield (op, a, u), copies, cost


def check(t, path):
    if len(t) == 2:
        return
    if t[0] == 'pi':
        assert t[2] not in path
        check(t[1], path+(t[2],))
    else:
        check(t[1], path)
        check(t[2], path)


@cache
def raw(n, ctx):
    if n == 1:
        return (S, *(('v', i) for i in range(ctx)))
    return (*(pi(t, S) for t in raw(n-1, ctx)),
            *(lam(S, t) for t in raw(n-1, ctx+1)),
            *(app(a, b) for i in range(1, n-1)
              for a in raw(i, ctx) for b in raw(n-1-i, ctx)))


def search(n):
    stats = Counter()
    todo = []
    for k in range(1, n+1):
        for t in raw(k, 0):
            if size(t):
                todo.append(label(t, count(1)))
    seen = set(todo)
    stats['seeds'] = len(seen)
    for t in todo:
        check(t, ())
        nxt = list(edges(t))
        assert [u for u, _, _ in nxt] == list(ref['steps'](t))
        stats['edges'] += len(nxt)
        for u, copies, cost in nxt:
            if copies:
                stats['charged' if cost else 'free copies'] += 1
            if not cost and u not in seen:
                assert len(seen) < 500000
                seen.add(u)
                todo.append(u)
    stats['states'] = len(seen)
    print('All terms through size', n, dict(stats))


def marked(code, a, b, result):
    # Encode extra fields using application tuples so both substitution
    # implementations respect the scopes of the body and result type.
    return lam(app(('s', code), a), app(b, result))


def unpack(t):
    return t[1][1][1], t[1][2], t[2][1], t[2][2]


def plain(t):
    if len(t) == 2:
        return t
    if t[0] == 'lam':
        _, a, b, _ = unpack(t)
        return lam(plain(a), plain(b))
    return t[0], plain(t[1]), plain(t[2])


def names(t):
    if len(t) == 2:
        return set()
    if t[0] == 'lam':
        k, a, b, c = unpack(t)
        sub = names(a) | names(b) | names(c)
        assert k not in sub
        return sub | {k}
    return names(t[1]) | names(t[2])


def x_tree(t, d=0):
    if t[0] == 'pi':
        return x_tree(t[1], d) and x_tree(t[2], d+1)
    return t[0] == 's' or (t[0] == 'v' and t[1] <= d)


def medges(t, stats):
    if len(t) == 2:
        return
    if t[0] == 'lam':
        k, a, b, c = unpack(t)
        for u in medges(a, stats):
            yield marked(k, u, b, c)
        for u in medges(b, stats):
            yield marked(k, a, u, c)
        for u in medges(c, stats):
            stats['inside result'] += 1
            yield marked(k, a, b, u)
        return
    op, f, a = t
    if op == '@' and f[0] == 'lam':
        _, _, b, _ = unpack(f)
        # No typing assumptions on this enumeration. The additional
        # annotation test in the note is only sound for typed inputs.
        u = inst(b, a)
        assert u == ref['beta'](b, a)
        assert plain(u) == ref['beta'](plain(b), plain(a))
        if uses(b) <= 1 or rigid(plain(a)) or x_tree(b):
            stats['copied lambdas'] += uses(b) > 1 and bool(names(a))
            yield u
        else:
            stats['skipped'] += 1
    for v in medges(f, stats):
        yield op, v, a
    for v in medges(a, stats):
        yield op, f, v


@cache
def shapes(n, ctx):
    # Each lambda has three children. All fields count toward the bound.
    if n == 1:
        return raw(1, ctx)
    return (*((op, a, b) for i in range(1, n-1) for op in ('pi', '@')
              for a in shapes(i, ctx)
              for b in shapes(n-i-1, ctx+(op == 'pi'))),
            *(('L', a, b, c) for i in range(1, n-2) for j in range(1, n-i-1)
              for a in shapes(i, ctx) for b in shapes(j, ctx+1)
              for c in shapes(n-i-j-1, ctx+1)))


def encode(t, ids):
    if len(t) == 2:
        return t
    if t[0] == 'L':
        return marked(next(ids), *(encode(u, ids) for u in t[1:]))
    return t[0], encode(t[1], ids), encode(t[2], ids)


def marked_trials(n):
    seeds = []
    for k in range(1, n+1):
        for v in shapes(k, 0):
            u = encode(v, count(1))
            if len(names(u)) >= 2:
                seeds.append(u)
    a = marked(1, S, x, S)
    # All four arguments contain lambdas. Some expand under a later binder.
    args = (a, arr(a, marked(6, S, x, S)),
            app(marked(2, S, S, marked(6, S, x, S)), a),
            app(marked(2, S, pi(x, y), S), a))
    for arg in args:
        for b in (pi(x, y), app(x, x), marked(3, x, y, y), marked(3, S, y, y)):
            seeds.append(app(marked(4, S, b, S), arg))
    seen = set(seeds)
    stats = Counter(seeds=len(seeds))
    for t in seeds:
        before = names(t)
        for u in medges(t, stats):
            assert names(u) <= before
            stats['steps'] += 1
            if u not in seen:
                assert len(seen) < 500000
                seen.add(u)
                seeds.append(u)
    stats['states'] = len(seen)
    print('Marked syntax through size', n, 'and controls:', dict(stats))


def controls():
    lit = Literal(1, 3)
    j = arr(S, S)
    i = lam(j, x)
    f = lam(S, arr(x, S))
    dup = lam(j, app(x, app(x, S)))
    # A J-normal assignment can still have an ordinary beta reduct.
    blocked = app(dup, f)
    assert lit.sorted((), blocked)
    assert arr(j, S) in lit.types((blocked,), x)
    assert list(ref['steps'](blocked)) == [app(f, app(f, S))]
    # Neutral in x now, functional after substitution. Contract under x first.
    original = app(lam(arr(j, j), app(dup, app(x, f))), i)
    assert lit.ep((), original, S)
    w = erase(original)
    assert size(w) == 1
    w, growth, cost = list(edges(w))[1]
    assert growth == cost == 1
    w, _, cost = next(edges(w))
    assert not cost
    assert pi(pi(S, S), S) in ref['closure'](w)

    # An affine-looking occurrence below a binder can be duplicated before
    # beta contraction. The upgraded rule cannot use a single earlier count.
    k = arr(j, S)
    caller = app(lam(k, app(lam(j, app(y, x)), f)), dup)
    assert lit.ep((), caller, S)
    t = erase(caller)
    assert uses(t[1][2][1][2]) == 1
    t, _, _ = next(edges(t))
    t, _, _ = list(edges(t))[1]
    assert uses(t[1][2]) == 2
    assert next(edges(t))[2] == 1

    # F = λz:S.(λw:S.z) S. The only f occurrences in the inner
    # introduction are in the chosen codomain (λ_:S.S) (f (f S)).
    arg = marked(1, S, app(marked(2, S, y, S), S), S)
    hidden = app(marked(3, S, S, S), app(y, app(y, S)))
    inner = marked(4, S, x, hidden)
    outer = marked(5, j, inner, pi(S, app(marked(6, S, S, S), app(y, app(y, S)))))
    assert not uses(plain(inner)) and uses(inner) == 2
    assert lit.ep((S, j), plain(hidden), S)
    assert S in ref['closure'](plain(hidden))
    assert lit.ep((), app(plain(outer), plain(arg)), j)
    assert not rigid(plain(arg)) and not x_tree(inner)
    a = inst(inner, arg)
    assert a == ref['beta'](inner, arg)
    subtree = unpack(a)[3][2]
    b = inst(unpack(subtree[1])[2], subtree[2])
    assert b == ref['beta'](unpack(subtree[1])[2], subtree[2])
    assert unpack(b[1])[0] == 2
    assert 2 in names(unpack(b[1])[2])
    print('Controls: open argument, exposed duplication and hidden duplication')


def tables():
    # A and B join at 1. Neither directly reaches the other.
    one = ('s', 1)
    a = app(lam(arr(S, S), x), lam(S, x), one)
    b = app(lam(S, app(lam(S, y), x)), one)
    assert one in ref['closure'](a) & ref['closure'](b)
    assert b not in ref['closure'](a) and a not in ref['closure'](b)
    trials = [((u,), m, ty) for u, v in ((a, b), (b, a))
              for m, ty in ((x, v), (lam(S, y), arr(S, v)))]
    q = Batch(2, range(4096))
    # These facts suffice for explicit ordinary derivations of all four.
    seed = q.mask[0, 0] & q.mask[1, 0] & q.mask[0, 0, 0]
    decisions = [q.ep(*t) for t in trials]
    for d in decisions:
        assert not d.unknown and not (seed & ~d.yes)
    for i in range(4096):
        lit = Literal(2, i)
        for t, d in zip(trials, decisions):
            yes = lit.ep(*t)
            assert bool(d.yes >> i & 1) == yes != bool(d.no >> i & 1), (t, i)
            if yes:
                ctx, m, ty = t
                assert ty not in lit.types(ctx, m)
        lit.types.cache_clear()
    print('Two-sort systems:', 4096, 'sufficient base:', seed.bit_count(),
          'final expansions:', [d.yes.bit_count() for d in decisions])


def slow(t, hide):
    # A new declaration for the whole call. Delay in its domain and body.
    _, a, b = head(t)
    delayed = app(lam(S, app(lam(S, y), x)), a) if hide else a
    return pi(delayed, app(lam(S, lift(b)), S))


def push(t, u, hide):
    # See make() in retention.py. Supply h u at a different type.
    decl = slow(u, hide)
    v = pi(decl, head(t)[2])
    target = inst(lift(v[2], 1, 1), x)
    body = pi(lift(v), app(lift(g, 2), lift(target), lam(S, app(y, z))))
    return app(lam(decl, body), app(h, u)), t


def examples(n):
    stats = Counter()
    q = Batch(1, [3], cap=10, queries=60000)
    for k in range(1, n+1):
        for word in product((0, 1), repeat=k):
            t, u = chain(('static', 'static'))
            for hide in word:
                t, u = push(t, u, hide)
            q.clear()
            assert q.ep(CTX, source(t, u), S).yes, word
            stats['typed'] += 1
            t, u = (prepare(r, CTX, Counter()) for r in (t, u))
            for hide in reversed(word):
                a, w = look(t)
                d = a[1]
                assert head(d) == d and d != w and head(w) != d
                e = erase(d)
                assert e[0] == 'pi'
                if hide:
                    assert e != head(erase(w))
                    e, growth, cost = next(edges(e))
                    assert not cost and growth
                    e, _, cost = next(edges(e))
                    assert not cost
                    stats['free copies'] += 1
                assert e == head(erase(w))
                stats['misaligned'] += 1
                t, u = u, w
    print('Whole supplies:', dict(stats))


if __name__ == '__main__':
    controls()
    tables()
    search(10)
    marked_trials(11)
    examples(4)
