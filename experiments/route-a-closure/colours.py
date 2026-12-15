"""Can deterministic, symmetric product rules with only terminal gaps simulate a PTS?

Positive checks use literal finite assignment sets or the sparse R checker.
No bounded failure is used as evidence of an EP counterexample.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement, product

from audit import Literal, raw, ref
from beta import steps
from checker import Answers, relations
from hunt import tables
from loops import S, app, arr, lam, loop, pi, x, y, z
from tables import Sparse


def sort(i):
    return ('s', i)


def entries(n, code):
    return {f for i, f in enumerate(relations(n)) if code >> i & 1}


def pack(n, facts):
    # For the small literal checker only.
    return sum(1 << i for i, f in enumerate(relations(n)) if f in facts)


class Translation:
    def __init__(self, n, facts):
        self.n = self.size = n
        choices = [
            sorted((f[0], f[2]) for f in facts if len(f) == 3 and f[1] == b)
            for b in range(n)]
        h, level, w, k0, k1, spare = [self.fresh() for _ in range(6)]
        self.h, self.w = sort(h), sort(w)
        self.level, self.bit, self.spare = level, w, spare
        self.ax = {f for f in facts if len(f) == 2} | {(h, level), (w, k0), (w, k1)}
        special = {}

        def assign(a, b, c):
            # None reserves a missing entry. Never fill it by default.
            assert (a, b) not in special and (b, a) not in special
            special[a, b] = special[b, a] = c

        keys = [k0, k1]
        while len(keys) < max(map(len, choices)):
            self.w = arr(self.w, self.w)
            new = []
            for r, s in combinations_with_replacement(keys, 2):
                new.append(self.fresh())
                assign(r, s, new[-1])
            keys = new
        self.keys = set(keys)
        self.left = [self.fresh() for _ in range(n)]
        self.right = {e: self.fresh() for e in sorted({e for row in choices for e in row})}
        dead = self.fresh() if not all(choices) else None
        self.dead = dead
        for a, left in enumerate(self.left):
            assign(level, a, left)
            for (i, c), right in self.right.items():
                assign(left, right, c if i == a else None)
            if dead is not None:
                assign(left, dead, None)
        for b, options in enumerate(choices):
            for j, key in enumerate(keys):
                val = self.right[options[j % len(options)]] if options else dead
                assign(key, b, val)
        self.rules = {(a, b): special.get((a, b), spare)
                      for a, b in product(range(self.size), repeat=2)}
        self.facts = self.ax | {(a, b, c) for (a, b), c in self.rules.items() if c is not None}

    def fresh(self):
        i = self.size
        self.size += 1
        return i

    def check(self, facts):
        live = {a for a, _ in self.ax}
        forbidden = {(self.left[a], r) for a in range(self.n)
                     for (i, _), r in self.right.items() if a != i}
        if self.dead is not None:
            forbidden.update((left, self.dead) for left in self.left)
        assert {p for p, c in self.rules.items() if c is None} == (
            forbidden | {(b, a) for a, b in forbidden})
        for (a, b), c in self.rules.items():
            assert self.rules[b, a] == c
            assert c is not None or a != b
            if c is None or c in live:
                assert a not in live and b not in live
        k = {b for a, b in self.ax if a == self.bit}
        t = self.w
        while t[0] == 'pi':
            assert t[1] == t[2]
            k = {self.rules[a, b] for a in k for b in k}
            t = t[1]
        assert k == self.keys
        built = {(a, b, c) for a, b in product(range(self.n), repeat=2)
                 for key in k if (c := self.rules[self.rules[self.level, a],
                                                 self.rules[key, b]]) is not None}
        assert built == {f for f in facts if len(f) == 3}

    def ctx(self, ctx):
        # Newest first. The two oldest markers are t:W, u:h.
        return tuple(arr(self.h, self.mark(a, tuple(range(len(ctx) - j - 1))))
                     for j, a in enumerate(ctx)) + (self.w, self.h)

    def mark(self, m, env=()):
        # None marks a dummy binder, integers count old binders.
        op = m[0]
        if op == 's':
            assert m[1] < self.n
            return m
        if op == 'v':
            return app(('v', env.index(m[1])), ('v', len(env)+1))
        a = self.mark(m[1], env)
        if op == '@':
            return app(a, lam(self.h, self.mark(m[2], (None,) + env)), ('v', len(env)))
        return op, arr(self.h, a), (op, self.w, self.mark(m[2], enter(env)))

    def erase(self, m, env=()):
        op = m[0]
        if op == 's':
            assert m[1] < self.n
            return m
        if op in ('lam', 'pi'):
            assert m[1][:2] == ('pi', self.h) and m[2][:2] == (op, self.w)
            return (op, self.erase(m[1][2], (None,) + env),
                    self.erase(m[2][2], enter(env)))
        assert op == '@'
        q, actual = m[1:]
        if actual == ('v', len(env)+1):
            if q[0] == 'v':
                assert env[q[1]] is not None
                return 'v', env[q[1]]
            assert q[:2] == ('lam', self.h)
            return self.erase(q[2], (None,) + env)
        assert actual == ('v', len(env))
        if q[0] == 'lam':
            assert q[1] == self.w
            return self.erase(q[2], (None,) + env)
        assert q[0] == '@' and q[2][:2] == ('lam', self.h)
        return app(self.erase(q[1], env), self.erase(q[2][2], (None,) + env))


def enter(env):
    return (None, 0) + tuple(None if v is None else v+1 for v in env)


def controls():
    # A closed type that defeats arbitrary renaming of literal occurrences.
    subject = pi(arr(S, S), pi(arr(S, S), pi(S, arr(app(z, x), app(y, x)))))
    assert Literal(2, 1059).types((), subject) == {S}
    flip = {0: 1, 1: 0}
    # The domain sorts for f and g must differ. Each may use either old axiom.
    options = {(a, b, c) for a, b, c in product(range(2), repeat=3)
               if c == 1 and flip[b] == flip[c] and flip[a] == c}
    assert options == {(0, 1, 1)}
    # Even functional axiom tables may force a collision of product outputs.
    only = {(0, 0), (0, 0, 1), (0, 0, 2), (1, 2, 0)}
    k = arr(S, S)
    term = app(lam(arr(k, k), S), lam(k, x))
    assert Literal(3, pack(3, only)).types((), term) == {S}
    split = Translation(3, only)
    split.check(only)
    lit = Literal(split.size, pack(split.size, split.facts))
    assert lit.types(split.ctx(()), split.mark(term)) == {S}
    # Reversing the source roles (1,2) makes the same output impossible.
    assert split.rules[split.left[1], split.right[1, 0]] == 0
    assert all(split.rules[split.left[2], split.rules[key, 1]] is None
               for key in split.keys)
    # Only one missing pair, checked too late. The inferred domain can change.
    b, h = sort(1), sort(2)
    domain = app(lam(S, x), S)
    f = {(0, 0), (0, 1), (1, 1), (0, 0, 0), (1, 1, 1)}
    old = Literal(2, pack(2, f))
    assert old.types((), domain) == {S}
    assert not old.types((b,), lam(domain, y))
    bad = {(0, 0), (0, 1), (1, 1), (2, 3)}
    for i, j in product(range(6), repeat=2):
        if i == j == 3:
            continue
        r = {(0, 0): 4, (1, 1): 5, (3, 4): 0, (3, 5): 1}.get((i, j), 3)
        bad.add((i, j, r))
    late = Literal(6, pack(6, bad))
    e = app(lam(h, lam(S, x)), z, S)
    assert late.types((b, h), lam(h, lam(e, z))) == {arr(h, arr(S, b))}
    c = Translation(2, f)
    new = Literal(c.size, pack(c.size, c.facts))
    assert not new.types(c.ctx((b,)), c.mark(lam(domain, y), (0,)))
    # A default at a mismatched pair would type an impossible product.
    test = c.mark(pi(domain, b))
    assert not old.types((), pi(domain, b)) and not new.types(c.ctx(()), test)
    i, j = c.left[0], c.right[1, 1]
    junk = c.spare
    filled = c.facts | {(i, j, junk), (j, i, junk)}
    assert Literal(c.size, pack(c.size, filled)).types(c.ctx(()), test) == {sort(junk)}
    # C015's Reforms condition can fail here. Reducing the assigned type helps.
    u = arr(c.h, b)
    v = arr(c.w, domain)
    target = arr(u, arr(c.w, S))
    assert new.sorted((), v) and new.sorted((), target)
    assert not new.types((), arr(u, v))
    assert target in new.types((v,), lam(u, y))
    print('PASS forced collision, false acceptance and rejection after repair')


def matrices():
    for n in (2, 3, 4):
        sizes = Counter()
        for code in tables(n):
            f = entries(n, code)
            c = Translation(n, f)
            c.check(f)
            sizes[len(c.keys)] += 1
        print('source sorts', n, 'tables', sum(sizes.values()),
              'marker outputs', sorted(sizes.items()))


def finite():
    env = (0,)
    terms = [m for i in (1, 3, 5) for m in raw(i, 1)]
    terms += [app(lam(S, x), x), app(lam(S, arr(x, x)), x),
              pi(app(lam(S, S), S), app(lam(S, x), y)),
              app(lam(S, lam(x, x)), S, S), lam(app(lam(S, S), S), app(lam(S, x), x)),
              pi(arr(S, S), pi(arr(S, S), pi(S, arr(app(z, x), app(y, x)))))]
    stats = Counter()
    for code in (1, 3, 17, 67, 231, 587, 1059, 1563, 2083, 2169, 3193, 4095):
        old = Literal(2, code)
        c = Translation(2, entries(2, code))
        new = Literal(c.size, pack(c.size, c.facts))
        thin = Thin(c, cap=6)
        ctx = (S,)
        marked = c.ctx(ctx)
        assert all(new.sorted(marked[j+1:], d) for j, d in enumerate(marked))
        for m in terms:
            t = c.mark(m, env)
            assert c.erase(t, env) == m
            original = ref['closure'](m)
            encoded = ref['closure'](t)
            assert {c.mark(a, env) for a in original} <= encoded
            for v in encoded:
                a = c.erase(v, env)
                assert a in original
                for u in steps(v):
                    assert u in encoded and c.erase(u, env) in {a, *ref['steps'](a)}
                    stats['projections'] += 1
                got = {c.erase(u, env) for u in new.types(marked, v)}
                assert got <= old.types(ctx, a)
                approx = thin.infer(marked, v)
                assert set(approx.types) <= new.types(marked, v)
                recovered = set().union(*(ref['closure'](u) for u in approx.types))
                assert recovered == new.types(marked, v)
                stats['reducts'] += 1
                stats['positive'] += bool(got)
            before = old.types(ctx, m)
            # Search for a missing R assignment on these finite controls.
            # Exact preservation in this direction is not used by the argument.
            after = {c.erase(u, env) for u in new.types(marked, t)}
            if before - after:
                stats['lost_exact'] += 1
            assert (before & {S, sort(1)}) <= after
            stats['sources'] += 1
        old.types.cache_clear()
        new.types.cache_clear()
    print('finite', sorted(stats.items()), 'exact gaps', stats['lost_exact'])


@lru_cache(60000)
def free(term):
    if term[0] == 's':
        return frozenset()
    if term[0] == 'v':
        return frozenset([term[1]])
    a, b = free(term[1]), free(term[2])
    return a | (b if term[0] == '@' else frozenset(i-1 for i in b if i))


@lru_cache(120000)
def rename(t, rho):
    if not free(t):
        return t
    if t[0] == 'v':
        j = rho[t[1]]
        assert j is not None
        return 'v', j
    scope = rho if t[0] == '@' else (0,) + tuple(i+1 if i is not None else None for i in rho)
    return t[0], rename(t[1], rho), rename(t[2], scope)


class Thin(Sparse):
    """Positive replay. Keep both marker arguments, drop unused intervening binders."""
    def infer(self, ctx, term):
        needed = set(free(term))
        for i, a in enumerate(ctx):
            if i in needed:
                needed.update(j+i+1 for j in free(a))
        assert all(0 <= i < len(ctx) for i in needed)
        if len(needed) == len(ctx):
            return super().infer(ctx, term)
        back = tuple(sorted(needed))
        idx = {old: new for new, old in enumerate(back)}
        rho = tuple(idx.get(i) for i in range(len(ctx)))
        small = tuple(rename(ctx[i], tuple(j-k-1 if j is not None else None
                                           for j in rho[i+1:])) for k, i in enumerate(back))
        ans = super().infer(small, rename(term, rho))
        return Answers({rename(ty, back): v for ty, v in ans.types.items()}, ans.uncertain)


def telescope():
    total = moved = 0
    a = app(lam(S, x), S)
    trials = [((a,), x), ((a,), pi(x, S)),
              ((arr(y, S), x, a), app(x, y)),
              ((pi(S, x), a), app(x, y))]
    for code in (17, 1563, 2169, 3193, 4095):
        old = Literal(2, code)
        c = Translation(2, entries(2, code))
        new = Literal(c.size, pack(c.size, c.facts))
        for ctx, m in trials:
            if not all(old.sorted(ctx[j+1:], d) for j, d in enumerate(ctx)):
                continue
            marked = c.ctx(ctx)
            env = tuple(range(len(ctx)))
            closed = c.mark(m, env)
            for d in marked:
                closed = pi(d, closed)
            assert new.sorted((), closed) == old.sorted(ctx, m)
            for v in ref['closure'](closed):
                assert new.sorted((), v) == bool(new.types((), v))
                if not new.types((), v):
                    continue
                assert new.types((), v) == {sort(c.spare)}
                fresh = ()
                for _ in marked:
                    assert v[0] == 'pi'
                    fresh, v = (v[1],) + fresh, v[2]
                assert fresh[-2:] == (c.w, c.h)
                for j, d in enumerate(ctx):
                    assert fresh[j][:2] == ('pi', c.h)
                    tail = (None,) + tuple(range(len(ctx) - j - 1))
                    e = c.erase(fresh[j][2], tail)
                    assert e in ref['closure'](d)
                    moved += e != d
                erased = c.erase(v, env)
                assert erased in ref['closure'](m) and old.sorted(ctx, erased)
                total += 1
    assert moved
    print('closed products with R sorts', total, 'changed declarations', moved)


def recursive():
    import beta
    # This limit only affects the raw encoded loop, including annotations.
    limit = beta.MAX_NODES
    try:
        beta.MAX_NODES = 400000
        for code in (1563, 4095):
            c = Translation(2, entries(2, code))
            check = Thin(c, cap=6)
            ctx = c.ctx(())
            u = loop()
            m = c.mark(u)
            assert check.ep(ctx, c.mark(beta.head_step(u)), S).yes
            projected = 0
            for k in range(97):
                assert check.ep(ctx, m, S).yes, (code, k, 'needs review')
                if m[0] == 'pi':
                    break
                v = beta.head_step(m, ref['beta'])
                assert v == beta.head_step(m)
                if c.erase(v) != u:
                    u = beta.head_step(u)
                    assert u == c.erase(v)
                    projected += 1
                m = v
            assert u == beta.head(loop()) and (k, projected) == (13, 6)
            states = len(check.memo)
            check.clear()
            assert check.ep(ctx, m, S).yes
            print('loop', code, 'steps', k, 'old steps', projected,
                  'queries together', states, 'fresh endpoint', len(check.memo))
    finally:
        beta.MAX_NODES = limit


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('assertions required')
    controls()
    matrices()
    finite()
    telescope()
    recursive()
    print('PASS controls. General EP UNKNOWN.')
