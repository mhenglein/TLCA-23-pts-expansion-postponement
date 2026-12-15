"""Search for persistent guarded paths. A raw cycle still needs ordinary typing."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product

import beta
from audit import Literal, ref
from beta import Limit, bounded, head, inst, lift
from challenge import raw
from checker import Batch, check_term, relations
from functions import spine
from loops import app, arr, lam, pi, x, y, z, w


E, G, P, B, Q, U = range(6)
ALL = frozenset(range(6))
GUARD, RESTRICT, END = {G, B}, {P, B, U}, {Q, U}
TABLES = [frozenset(v) for v in combinations(sorted(ALL), 4)
          if GUARD.intersection(v) and RESTRICT.intersection(v) and END.intersection(v)]


def table(v):
    ax = {(a, b) for a, b in product(v, repeat=2)
          if a not in END and (a not in GUARD or b in RESTRICT)}
    ru = {(a, b, c) for a, b, c in product(v, repeat=3)
          if a not in RESTRICT or b in END}
    return ax, ru


def maps(v, w):
    ax, ru = table(v)
    axes, rules = table(w)
    for image in product(sorted(w), repeat=len(v)):
        m = dict(zip(sorted(v), image))
        if (all(m[i] in GUARD for i in v & GUARD)
                and all((m[i], m[j]) in axes for i, j in ax)
                and all((m[i], m[j], m[k]) in rules for i, j, k in ru)):
            yield image


def tables():
    assert len(TABLES) == 13
    for v in TABLES + [ALL]:
        ax, ru = table(v)
        # Recompute the semantic guard test without relying on role tags.
        eligible = {g for g, _ in ax
                    if not any(i == g and p == j and (q, t) in ax
                               for i, j in ax for p, q, _ in ru for t in v)}
        assert eligible == v & GUARD
        for w in TABLES:
            assert list(maps(v, w)) == ([tuple(sorted(v))] if v == w else [])
    assert list(maps(ALL, ALL)) == [tuple(sorted(ALL))]


def covers(old, new):
    """One-way sufficient test. A guard may only become another guard."""
    if old[0] == 's':
        return old[1] not in GUARD or (new[0] == 's' and new[1] in GUARD)
    if old[0] == 'v':
        return new == old
    return (old[0] == new[0] and covers(old[1], new[1])
            and covers(old[2], new[2]))


def args(t):
    rest = []
    while t[0] == '@':
        rest.append(t[2])
        t = t[1]
    return reversed(rest) if t == x else None


def weak(t):
    u = head(t)
    assert u == spine(t, ref['beta'])
    return u


class Observer:
    def __init__(self, v):
        ax, ru = table(v)
        facts = relations(6)
        code = sum(1 << facts.index(edge) for edge in ax | ru)
        self.literal, self.batch = Literal(6, code), Batch(6, [code])
        a = E if E in v else P if P in v else B
        assert any((a, w) in ax and (w, w, j) in ru
                   for w in v for j in v - RESTRICT)
        self.a = 's', a
        self.c, self.t = arr(self.a, self.a), lam(self.a, x)
        self.h = pi(arr(self.c, self.a), app(x, self.t))
        self.moves = lru_cache(4096)(self._moves)

    def box(self, a, tag=0):
        # Never put t = λx:a.x here. Opening its x would insert t again.
        filler = app(x, lam(self.c, self.c))
        for _ in range(tag):
            filler = app(x, lam(self.c, arr(self.c, self.c)), filler)
        return app(x, lam(self.c, lift(arr(self.c, a))), filler)

    def returned(self, b):
        actual = args(b)
        if actual is None:
            return None
        ty = self.h
        for a in actual:
            p = weak(ty)
            if p[0] != 'pi':
                return None
            ty = bounded(inst(p[2], a))
            assert ty == ref['beta'](p[2], a)
        p = weak(ty)
        return p if p[0] == 'pi' else None

    def _moves(self, term):
        # Only H is free. Tags are unnecessary for paths, unlike R reflection.
        check_term(term, 1, 6)
        if term[0] in ('pi', 'lam'):
            _, a, b = term
            body = bounded(inst(b, self.box(a)))
            assert body == ref['beta'](b, self.box(a))
            out = self.moves(a) | self.moves(body)
            if term[0] == 'lam' and weak(a) in {('s', i) for i in GUARD}:
                p = self.returned(body)
                if p is not None:
                    out = out | {p}
            return out
        return frozenset().union(*(self.moves(a) for a in args(term) or ()))

    def marker(self, r, v, depth=1, h=x):
        # H (λf:C. f^depth V) gets (λf:C. f^depth V) t, which computes V.
        word = lift(v)
        for _ in range(depth):
            word = app(x, word)
        call = app(h, lam(self.c, word))
        return pi(arr(arr(r, v), self.a), app(x, lam(r, lift(call, 2))))

    def exact(self, p):
        check_term(p, 1, 6)
        assert self.literal.ep((self.h,), p, self.a)
        assert self.batch.ep((self.h,), p, self.a).yes


def distinguish(o, stats):
    # X:a, Y:a, g:X, k:Y→a. Can identifying X and Y invent a proof?
    a = o.a
    ctx = arr(y, a), y, a, a
    assert o.batch.valid(ctx) == (1, 0)
    assert not o.literal.ep(ctx, app(x, y), a)
    for tagged in (False, True):
        X, Y = o.box(a), o.box(a, int(tagged))
        k = o.box(arr(Y, a), 3)
        t = app(k, o.box(X, 2))
        assert o.literal.ep((o.h,), t, a) == (not tagged)
        ans = o.batch.ep((o.h,), t, a)
        assert not ans.unknown and ans.no == int(tagged)
    stats['tag_traps'] += 1


def tagged_terms(stats):
    """All terms of sizes 1,3,5 over one literal and the four declarations."""
    o = Observer(ALL)
    ctx = arr(y, o.a), y, o.a, o.a
    images = []

    def close(t):
        for i, v in enumerate(images):
            t = inst(t, lift(v, len(images) - i - 1))
        return t

    for i, a in enumerate(reversed(ctx)):
        images.insert(0, o.box(close(a), i))
    for size in (1, 3, 5):
        for t in raw(size, 4):
            old = o.literal.types(ctx, t)
            new = o.literal.types((o.h,), close(t))
            assert bool(old) == bool(new)
            assert {p for p in old if p[0] == 's'} == {p for p in new if p[0] == 's'}
            assert all(close(p) in new for p in old)
            stats['tag_subjects'] += 1
            stats['tag_typed'] += bool(old)


def control(o, r, stats):
    c, a = o.c, o.a
    p = o.marker(r, c)
    assert o.moves(p) == {c} and not o.moves(c)
    # Close the former free H as local g, and also test zero actual arguments.
    local = pi(o.h, p)
    zero = pi(c, pi(arr(arr(r, c), a), app(x, lam(r, z))))
    for s in (local, zero):
        o.exact(s)
        assert o.moves(s) == {c}
        stats['local_heads'] += 1
    assert not covers(p, c)
    if a[1] not in GUARD:
        assert covers(c, p)  # reverse comparison would lie
        stats['reverse_traps'] += 1
    # The bound z:p reappears below a call, as box(p). Its argument is scanned.
    inner = pi(arr(lift(p), a), app(x, y))
    t = pi(p, inner)
    opened = inst(inner, o.box(p))
    assert o.moves(o.box(p)) == o.moves(opened) == {c}
    assert o.returned(o.box(p)) == p
    for term in (p, t, opened):
        o.exact(term)
        stats['finite'] += 1
    for depth in range(4):
        u = o.marker(r, p, depth)
        o.exact(u)
        assert o.moves(u) == {c, p}
        stats['finite'] += 1
    # In tables with a terminal target, a guard annotation may be the result.
    # box(r) has type r. The next return isn't a product.
    no = lam(r, x)
    assert not o.moves(no)
    if (r[1], U) in o.literal.ax:
        assert o.literal.types((o.h,), no)
        stats['sort_exits'] += 1


def raw_control(o, r, seed, stats):
    # Self-application makes the marker return progressively larger products.
    # In both cases x:a rules out x x even in D.
    for grow in (False, True):
        arg = arr(o.c, x) if grow else x
        term = o.marker(r, app(y, y, arg), h=z)
        f = lam(o.a, lam(o.a, term))
        p = weak(app(f, f, seed))
        check_term(p, 1, 6)
        for _ in range(4):
            q, = o.moves(p)
            check_term(q, 1, 6)
            assert covers(p, q) and (p != q) == grow
            p = q
        stats['growing' if grow else 'exact_loop'] += 1

def delayed(o, body, index=0):
    """C018, result C. J and E require an extra argument of type C."""
    a, result, t = o.a, o.c, o.t

    def power(b):
        return arr(b, a)

    u = pi(a, arr(arr(power(power(x)), x), power(power(x))))
    tau = lam(power(power(u)), lam(a, lam(arr(power(power(x)), x),
              lam(power(y), app(w, lam(u, app(y, app(z, app(x, w, z)))))))))

    def sigma(t):
        return app(t, u, tau)

    def shift(t):
        return app(tau, sigma(t))

    def plus(p):
        return lam(u, app(lift(p), shift(x)))

    def step(c):
        return lam(power(u), app(lift(c), plus(x)))

    def ind(p):
        return pi(u, arr(app(sigma(x), lift(p)), arr(result, app(lift(p), x))))

    def diag(t):
        return pi(power(u), arr(app(sigma(lift(t)), x), arr(result, app(x, shift(lift(t))))))

    omega = app(tau, lam(power(u), ind(x)))
    delta = lam(u, arr(diag(x), result))

    def call(c, h):
        return app(c, delta, h, t, step(c))

    c = lam(power(u), lam(ind(x), lam(result, app(y, omega, plus(y), t))))
    # h binds four variables between the operator and its parameters.
    operator = ('v', 4) if body is None else lam(result, lift(body, 4, 1))
    h = lam(u, lam(app(sigma(x), delta),
              lam(result, lam(diag(z), app(operator, call(x, z))))))
    for _ in range(index):
        c, h = step(c), plus(h)
    return call(c, h)


def operator(o, r, word):
    # f:C, w:a, X:C, H. Build an operation and its proposed result separately.
    # X is the recursive function. V omits calls to the identity f.
    call = app(y, arr(o.c, x))
    w, v = lift(call), call
    for k in word:
        if k == 'f':
            w = app(x, w)
        elif k == 'l':
            w, v = arr(o.c, w), arr(o.c, v)
        elif k == 'r':
            w, v = arr(w, o.a), arr(v, o.a)
        else:
            w = o.marker(r, w, h=('v', 3))
            v = o.marker(r, v, h=z)
    ret = app(z, lam(o.c, w))
    top = pi(arr(arr(r, v), o.a), app(x, lam(r, lift(ret, 2))))
    return lam(o.a, top)


def height(o, p, ancestors=()):
    check_term(p, 1, 6)
    if any(covers(q, p) for q in ancestors):
        return float('inf')
    if len(ancestors) == 8:
        raise Limit('path')
    return max((1 + height(o, t, ancestors + (p,)) for t in o.moves(p)), default=0)


def impossible_domain(t, r):
    """A written Πx:r.(f u) needs an application at a terminal sort, even in D."""
    if len(t) == 2:
        return False
    if t[0] == 'pi' and t[1] == r and t[2][0] == '@':
        return True
    return impossible_domain(t[1], r) or impossible_domain(t[2], r)


def check_shift(o, stats):
    # The shifted call must be present literally, with no reduction under Π.
    b = lam(o.a, arr(o.c, app(y, x)))
    for i in (0, 1):
        c = delayed(o, b, i)
        assert o.batch.ep((), c, o.c).yes
        assert weak(app(c, o.a)) == arr(o.c, app(delayed(o, b, i+1), o.a))
        stats['shift'] += 1


def hunt(o, r, stats, lengths):
    # Check the open C018 construction, then use exact R substitution.
    skeleton = delayed(o, None)
    target = arr(o.c, o.c)
    assert o.batch.ep((target,), skeleton, o.c).yes
    for n in range(1, 4):
        for word in product('flrm', repeat=n):
            b = operator(o, r, word)
            ctx = o.c, o.h
            ok = o.literal.ep(ctx, b, o.c)
            ans = o.batch.ep(ctx, b, o.c)
            assert not ans.unknown and ok == bool(ans.yes)
            # Use a separate syntactic obstruction to D, independent of R search.
            blocked = impossible_domain(b, r)
            assert ok != blocked, word
            if blocked:
                stats['blocked'] += 1
                continue
            try:
                op = lam(o.c, b)
                assert o.batch.ep((o.h,), op, target).yes
                c = delayed(o, b)
                assert c == ref['beta'](skeleton, op)
                # Identical raw programs and observer declarations share paths.
                key = o.h, c
                if key not in lengths:
                    p = weak(app(c, o.a))
                    assert p[0] == 'pi'
                    lengths[key] = height(o, p)
                h = lengths[key]
                assert h == word.count('m') + 1, (word, h)
                stats[f'height_{h}'] += 1
            except (Limit, RecursionError):
                stats['unknown'] += 1


if __name__ == '__main__':
    beta.MAX_NODES = 96000
    tables()
    counts, trials, paths = Counter(), Counter(), {}
    tagged_terms(counts)
    for palette in TABLES + [ALL]:
        obs = Observer(palette)
        assert obs.literal.ep((obs.h,), obs.a, obs.a)
        distinguish(obs, counts)
        check_shift(obs, counts)
        for g in sorted(palette & GUARD):
            control(obs, ('s', g), counts)
            raw_control(obs, ('s', g), ('s', min(palette - GUARD)), counts)
            hunt(obs, ('s', g), trials, paths)
    print('controls', dict(sorted(counts.items())))
    print('recursive programs', dict(sorted(trials.items())), 'distinct typed inputs', len(paths))
