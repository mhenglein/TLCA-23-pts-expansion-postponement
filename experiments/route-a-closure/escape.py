"""Test candidate recursive product equations. See notes/route-a-escape.md."""
from collections import Counter
from itertools import permutations, product
import json

from audit import Literal
from beta import inst, lift
from checker import Batch, Decision
from forced import N, ONE, Table, both, expose, frame, labels, outer, pairs, single
from loops import S, app, arr, lam, loop, x


def systems(n):
    # The first n vertices are recursive. Then X0:0, X1:1, literal 0, literal 1.
    edges = tuple(product(range(n+4), repeat=2))
    for rows in product(edges, repeat=n):
        if all((i+1) % n in row for i, row in enumerate(rows)):
            yield rows


def analyze(t, rows, anchor, loss):
    leaves = (*single, *t.ax)

    def advance(state):
        env = state + leaves
        return tuple(t.form(env[a], env[b]) for a, b in rows)

    def fixed(state):
        while (new := advance(state)) != state:
            state = new
        return state

    seed = tuple(single[i] for i in anchor)
    if any(s not in v for s, v in zip(anchor, advance(seed))):
        return 0
    low = fixed(seed)
    high = fixed((both,)*len(rows))

    # Independent check: enumerate every assignment of sets above the seed.
    # Compute rule outputs directly from individual input pairs.
    points = []
    for sets in product(*[(s, both) for s in seed]):
        env = sets + leaves
        if all({v for i, j in pairs if i in env[a] and j in env[b]
                for v in t.ru[i, j]} == s for (a, b), s in zip(rows, sets)):
            points.append(sets)
    assert low in points and high in points
    assert all(l <= v <= h for z in points for l, v, h in zip(low, z, high))
    strict = {i for i, (l, h) in enumerate(zip(low, high)) if l != h}
    if not strict:
        return 1
    if any(anchor[i] not in loss for i in strict):
        return 2

    # Ignore the prescribed input labels. Could a finite pair of ordinary
    # formation trees then explain the two outputs at every strict vertex?
    env = high + leaves
    for order in permutations(strict):
        later = strict.copy()
        for i in order:
            a, b = rows[i]
            left = single if a in later else (env[a],)
            right = single if b in later else (env[b],)
            if not any(t.form(u, v) == both for u, v in product(left, right)):
                break
            later.remove(i)
        else:
            return 3
    return 2


def screen(n, tables):
    stats = Counter()
    hits = [set() for _ in range(3)]
    widths = tuple(systems(n))
    for table, loss in tables:
        for rows, seed in product(widths, product(labels, repeat=n)):
            count = analyze(table, rows, seed, loss)
            for i in range(count):
                stats[i] += 1
                hits[i].add(table.code)
    return {key: (stats[i], len(hits[i])) for i, key in enumerate(
        ('anchored', 'larger_greatest', 'passes_unmarked_comparison'))}


def tagged(i, j, a, b):
    return ('pi', i, j), a, lift(b)


def mark_fixed(t):
    # All remaining products come from the one-sort part of the C018 proof.
    if len(t) == 2:
        return t
    op, a, b = t
    return (('pi', 0, 0) if op == 'pi' else op), mark_fixed(a), mark_fixed(b)


def erase(t):
    if len(t) == 2:
        return t
    op, a, b = t
    return ('pi' if isinstance(op, tuple) else op), erase(a), erase(b)


def streams():
    # k : 0 -> 1. Opaque K = k (1 -> 1) demands 110 even after reduction.
    ctx = (arr(S, ONE),)
    k = app(x, tagged(1, 1, ONE, ONE))
    yes, no = Decision(1, 2, 0), Decision(0, 3, 0)
    batch = Batch(2, [3193, 2169], cap=32, queries=50000)
    assert batch.ep(ctx, erase(k), ONE) == yes
    count = unknown = 0
    for positive in (False, True):
        domain = tagged(0, 0, x, S) if positive else x
        body = tagged(0, 1, domain, lift(k))
        for i in range(4):
            # The ambient k is one binder above X. Compare two beta engines.
            marked = mark_fixed(loop(body, i))
            child = mark_fixed(loop(body, i+1))
            expected = tagged(0, 1, tagged(0, 0, child, S) if positive else child, k)
            assert inst(body, child) == expected
            expose(marked, expected, 6+2*i)
            a, r = erase(marked), erase(expected)
            assert a == loop(erase(body), i)
            m = lam(ONE, lam(lift(a), N))
            assert batch.ep(ctx, m, outer(a, S)) == yes
            assert batch.ep(ctx, a, S) == batch.ep(ctx, r, S) == yes
            assert batch.ep(ctx, a, ONE) == no
            assert batch.ep(ctx, r, ONE) == (yes if positive else no)
            if positive:
                # Direct ending, then a target requiring the final expansion.
                t = outer(r, ONE)
                expanded = app(lam(ONE, x), t)
                expose(expanded, t, 1)
                assert batch.ep((ONE,)+ctx, lam(lift(a), N), lift(frame(a))) == yes
                for target in (t, expanded):
                    assert batch.ep(ctx, target, ONE) == yes
                    hit = batch.ep(ctx, m, target)
                    assert (hit.yes | hit.unknown) & 1
                    unknown += hit.unknown & 1
            count += 1
    return dict(cases=count, blind_unknown=unknown)


def alignment():
    # A raw tree 0 -> 1 with equal children can be forged on the wrong tag.
    # Test exactly when forgetting the class would give a false R:1.
    b = app(lam(S, S), S)
    u = arr(S, b)
    wrong = []
    for code in range(4096):
        t = Table(code)
        possible = {e for e in pairs if t.ru[e] == both}
        if not possible:
            continue
        spec = Literal(2, code)
        actual = {(i, j) for i, j, k in spec.ru if k == 0
                  and ('s', i) in spec.types((), S)
                  and ('s', j) in spec.types((), b)}
        types = spec.types((), u)
        assert bool(actual) == (S in types)
        if actual and ONE not in types:
            assert possible.isdisjoint(actual)
            wrong.append(code)
        spec.types.cache_clear()
    assert 211 in wrong
    return len(wrong)


def split():
    # A forced split at one requested label can coexist with both R sorts.
    spec = Literal(2, 147)
    raw = app(lam(S, arr(x, x)), N)
    copies = arr(N, N)
    assert spec.types((), raw) == {S}
    assert spec.types((), copies) == spec.types((), N) == {S, ONE}
    assert spec.ep((), copies, S) and spec.ep((), copies, ONE)
    ways = {(a, b, i, j, k, l, r) for a, b, r in spec.ru
            for i, j, p in spec.ru for k, l, q in spec.ru
            if (a, b) == (p, q) and all((0, v) in spec.ax for v in (i, j, k, l))}
    assert ways == {(0, 0, 0, 0, 0, 0, 0), (0, 1, 0, 0, 0, 1, 1)}
    for i, j, _ in spec.ru:
        token = tagged(i, j, S, S)
        expose(app(lam(S, arr(x, x)), token), arr(token, token), 1)
    return len(ways)


if __name__ == '__main__':
    tables = []
    for code in range(4096):
        table = Table(code)
        if loss := table.losses():
            tables.append((table, loss))
    assert len(tables) == 60
    results = {n: screen(n, tables) for n in (1, 2)}
    assert list(results[1].values()) == [(496, 60), (98, 32), (50, 32)]
    assert list(results[2].values()) == [(9100, 60), (2050, 60), (1122, 60)]
    wrong = alignment()
    assert wrong == 169
    print(json.dumps(dict(graphs=results, streams=streams(), copy_proofs=split(),
                          wrong_class=wrong)))
