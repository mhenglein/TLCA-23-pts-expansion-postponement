"""Search for a loss on a single chain. Requires an independent D_all seed.

A query with an integer target asks for a literal sort. A term target
is a known ordinary type in the full table and asks for its conversion
class. We assume the context declarations, as in the note. No comparison
of arbitrary types is made here. A budget hit is never a counterexample.
"""
from collections import Counter, deque
from functools import lru_cache
from itertools import product

import beta
from audit import Literal, ref
from beta import Limit, bounded, head, inst, lift, steps
from challenge import raw
from checker import Batch, check_term, relations
from loops import S, x, y, z, app, lam, pi, arr, loop


def split(ctx, term):
    path = []
    while term[0] in ('lam', '@'):
        op, a, b = term
        if op == 'lam':
            path.append((op, a))
            ctx, term = (a,) + ctx, b
        else:
            path.append((op, b))
            term = a
    return ctx, term, tuple(path)


def output(path, target):
    # For a sort or product leaf only. A pop can only remove a push.
    depth = 0
    for op, _ in reversed(path):
        depth += 1 if op == 'lam' else -1
        assert depth >= 0
    if isinstance(target, int):
        assert not depth
        return target
    for _ in range(depth):
        p = head(target)
        assert p[0] == 'pi'
        target = p[2]
    c = head(target)
    assert c[0] == 's'
    return c[1]


class Game:
    def __init__(self, n, codes, cap=128, allow=None):
        self.n, self.cap = n, cap
        self.allow = allow
        self.all = (1 << len(codes)) - 1
        self.stats = Counter()
        self.bits = {
            t: sum(1 << i for i, code in enumerate(codes) if code >> j & 1)
            for j, t in enumerate(relations(n))}
        self.pairs = {}
        for p, q in product(range(n), repeat=2):
            mask = 0
            for k in range(n):
                mask |= self.bits[p, q, k]
            if mask:
                self.pairs[p, q] = mask
        self.query = lru_cache(40000)(self._query)

    def formation(self, ctx, a, b, bits, out=None):
        won = 0
        for (p, q), rule in self.pairs.items():
            if out is not None:
                rule = self.bits[p, q, out]
            trying = bits & rule & ~won
            if trying:
                trying = self.query(ctx, a, p, trying)
                if trying:
                    won |= self.query((a,) + ctx, b, q, trying)
        return won

    def _query(self, ctx, term, goal, bits):
        self.stats['queries'] += 1
        if self.stats['queries'] > 200000:
            raise Limit('queries')
        scope, leaf, path = split(ctx, term)
        op, a, *rest = leaf
        if op == 'v':
            u = lift(scope[a], a + 1)
        else:
            c = output(path, goal)
            u = ('s', c)
            if op == 's':
                bits &= self.bits[a, c]
            else:
                assert op == 'pi'
                bits = self.formation(scope, a, rest[0], bits, c)
        return self.play(scope, u, path, goal, bits) if bits else 0

    def play(self, ctx, u, path, goal, bits):
        while path and path[-1][0] == '@':
            path, (_, arg) = path[:-1], path[-1]
            p = head(u)
            assert p[0] == 'pi'
            bits = self.query(ctx, arg, p[1], bits)
            if not bits:
                return 0
            u = bounded(inst(p[2], arg))
        if not path:
            if isinstance(goal, int) and head(u) != ('s', goal):
                return 0
            return bits
        path, (_, a) = path[:-1], path[-1]
        assert a == ctx[0]
        scope = ctx[1:]
        # Positive search only. A shortcut commits to a particular legal step.
        if self.allow and self.allow(ctx, u) and (v := erase(u)) is not None:
            u = v
            self.stats['erase'] += 1
        todo, seen, won = deque([u]), set(), 0
        while todo:
            w = todo.popleft()
            if w in seen:
                continue
            if len(seen) >= self.cap:
                raise Limit('choices')
            seen.add(w)
            self.stats['cuts'] += 1
            fits = self.formation(scope, a, w, bits & ~won)
            if fits:
                won |= self.play(scope, pi(a, w), path, goal, fits)
                if won == bits:
                    return won
            direct = beta.head_step(w)
            if direct is not None:
                todo.appendleft(direct)
            todo.extend(v for v in steps(w) if v != direct)
        return won


T = ('s', 1)
K = app(lam(S, S), S)


def literal_trials(stats):
    # All generated sorted tasks have an independent R proof in the full
    # two-sort table, hence the D_all promise. Check both possible outputs.
    palettes = [1, 3, 19, 25, 231, 1029, 1563, 2169, 3193, 4095]
    g = Game(2, palettes)
    engines = [Literal(2, code) for code in palettes]
    full = engines[-1]
    for ctx in ((S,), (arr(S, T),), (pi(S, x),)):
        for n in (1, 3, 5, 7):
            for m in raw(n, len(ctx)):
                if not {S, T}.intersection(full.types(ctx, m)):
                    continue
                for q in range(2):
                    bits = g.query(ctx, m, q, g.all)
                    for i, spec in enumerate(engines):
                        expect = ('s', q) in spec.types(ctx, m)
                        assert bool(bits >> i & 1) == expect, (ctx, m, q, palettes[i])
                        stats['literal'] += 1
                        stats['yes'] += expect

    # Include wrong outputs on a term sorted in the full table.
    codes = range(4096)
    g = Game(2, codes)
    f = arr(app(lam(S, arr(S, x)), T), S)
    one = lam(S, S)
    u = app(x, one)
    v = app(x, lam(S, app(lam(S, S), x)))
    cases = [
        ((T,), x, 0), ((T,), x, 1), ((f,), u, 0), ((f,), v, 0),
        ((pi(S, x),), app(x, S), 0),
        ((pi(S, x),), app(x, T), 1),
        ((arr(S, arr(S, S)),), app(x, S, K), 0),
        ((), app(lam(S, lam(S, y)), S, T), 0),
        ((), pi(K, pi(x, y)), 0), ((), pi(K, pi(x, y)), 1),
        ((), app(lam(arr(S, T), app(x, S)), one), 1),
        ((), app(lam(S, app(lam(S, x), x)), S), 0)]
    answers = []
    for ctx, term, q in cases:
        assert any(full.ep(ctx, term, s) for s in (S, T))
        answers.append(g.query(ctx, term, q, g.all))
    for i in codes:
        spec = Literal(2, i)
        for (ctx, term, q), mask in zip(cases, answers):
            expect = ('s', q) in spec.types(ctx, term)
            assert bool(mask >> i & 1) == expect, (ctx, term, q, i)
            stats['all_tables'] += 1
        spec.types.cache_clear()
    assert answers[0] == 0 and answers[1] == g.all
    # Checking any available result of 0 would accept the wrong lambda.
    bad = code_for(2, {(0, 0), (1, 0), (0, 0, 0)})
    assert Literal(2, bad).ep((), f, S)
    assert Literal(2, bad).types((), one)
    assert not (answers[2] >> bad & 1)
    assert (answers[2] >> (bad | 2)) & 1


def code_for(n, facts):
    rel = relations(n)
    return sum(1 << rel.index(f) for f in facts)


def machine(depth):
    """C018 with an extra continuation. All calls in the cycle are saturated."""
    def bind(op, a, body):
        v = object()
        return op, a, v, body(v)

    def fn(a, b):
        return bind('lam', a, b)

    def dep(a, b):
        return bind('pi', a, b)

    def to(a, b):
        return dep(a, lambda _: b)

    def read(t, scope=()):
        if not isinstance(t, tuple):
            return 'v', scope.index(t)
        if t == S:
            return S
        if t[0] == '@':
            return app(read(t[1], scope), read(t[2], scope))
        op, a, v, b = t
        return op, read(a, scope), read(b, (v,) + scope)

    def p(a):
        return to(a, S)

    gvar = object()

    def cover(m):
        for _ in range(depth):
            m = app(gvar, m)
        return m

    answer = cover(S)

    def r(a):
        return to(a, answer)

    u = dep(S, lambda a: to(to(p(p(a)), a), p(p(a))))
    tau = fn(p(p(u)), lambda t: fn(S, lambda a: fn(to(p(p(a)), a),
          lambda f: fn(p(a), lambda k: app(t, fn(u, lambda v:
          app(k, app(f, app(v, a, f)))))))))

    def sigma(v):
        return app(v, u, tau)

    def d(v):
        return app(tau, sigma(v))

    def plus(b):
        return fn(u, lambda v: app(b, d(v)))

    def j(b):
        return dep(u, lambda v: to(app(sigma(v), b), r(r(app(b, v)))))

    def e(v):
        return dep(p(u), lambda b: to(app(sigma(v), b), r(r(app(b, d(v))))))

    omega = app(tau, fn(p(u), j))
    delta = fn(u, lambda v: r(e(v)))
    hvar = object()

    def out(m):
        return app(hvar, cover(app(fn(r(S), lambda _: S), fn(S, lambda _: m))))

    def forward(b, h):
        return fn(u, lambda v: fn(app(sigma(v), plus(b)), lambda t:
               fn(r(app(plus(b), v)), lambda k: out(app(h, d(v), t, k)))))

    def shift(v, c):
        return fn(p(u), lambda b: fn(app(sigma(v), b), lambda h:
               fn(r(app(b, d(v))), lambda k: out(app(c, plus(b), h, k)))))

    def send(v, c):
        return fn(app(delta, v), lambda f: out(app(f, c)))

    def receive(v, t):
        return fn(e(v), lambda c: out(app(c, delta, t, send(d(v), shift(d(v), c)))))

    c0 = fn(p(u), lambda b: fn(j(b), lambda h: fn(r(app(b, omega)),
            lambda k: out(app(h, omega, forward(b, h), k)))))
    h0 = fn(u, lambda v: fn(app(sigma(v), delta), lambda t:
            fn(r(app(delta, v)), lambda k: out(app(k, receive(v, t))))))
    term = app(c0, delta, h0, send(omega, shift(omega, c0)))
    return read(term, (hvar, gvar))


H, G = pi(S, x), arr(S, S)


def cover(m, depth):
    for _ in range(depth):
        m = app(y, m)
    return m


def mask(m, depth):
    answer = cover(S, depth)
    return cover(app(lam(arr(S, answer), S), lam(S, lift(m))), depth)


def erase(t):
    prefix = []
    while t[0] == '@' and t[1][0] == 'v':
        prefix.append(t[1])
        t = t[2]
    if t[0] != '@' or t[1][0] != 'lam' or t[1][2] != S:
        return None
    out = beta.head_step(t)
    for f in reversed(prefix):
        out = app(f, out)
    return out


def advance(t, depth):
    # Traverse a single chain with no reductions chosen at lambdas.
    ctx, leaf, path = split((H, G), t)
    assert leaf == ('v', len(ctx)-2) and ctx[-2:] == (H, G)
    u = H
    for op, a in reversed(path):
        if op == 'lam':
            assert ctx[0] == a
            u, ctx = pi(a, u), ctx[1:]
        else:
            f = head(u)
            assert f[0] == 'pi'
            u = bounded(inst(f[2], a))
    assert ctx == (H, G) and erase(u) == cover(S, depth)
    # Independent computation by head beta on actual code, without lookup.
    v, arity = t, 0
    while True:
        b = beta.head_step(v, ref['beta'])
        if b is None:
            break
        v, arity = b, arity + 1
        assert arity <= 3
    assert v == app(x, u)
    tail = u
    for _ in range(depth):
        assert tail[1] == y
        tail = tail[2]
    m = ref['beta'](tail[2][2], S)
    assert mask(m, depth) == u
    assert (head(u) == u) == bool(depth)
    return m, arity


def pair(depth, a=S):
    m, ans = machine(depth), cover(S, depth)
    k = arr(arr(a, ans), S)

    def call(arg):
        return pi(H, pi(k, app(x, lam(a, lift(arg, 2)))))

    src = call(app(lam(ans, x), m))
    dst = call(m)
    redex = src[2][2][2][2]
    assert ref['beta'](redex[1][2], redex[2]) == dst[2][2][2][2]
    return src, dst


def control(stats):
    # C016. Only reducing K in the register gives a legal second input.
    facts = {(0, 0), (0, 1), (1, 2), (0, 0, 3), (2, 1, 3)}
    code = code_for(4, facts)
    spec = Literal(4, code)
    g = Game(4, [code])
    goal, m = arr(T, S), lam(T, y)
    assert spec.ep((K,), m, goal) and not spec.ep((K,), K, T)
    assert g.query((K,), m, goal, 1) == 1
    assert spec.types((T, K), y) == {K, S}
    assert not spec.sorted((K,), arr(T, K)) and spec.sorted((K,), goal)
    stats['forced_change'] += 1

    # If validity is forgotten, a lookup need not give a real R proof.
    assert Game(1, [0]).query((S,), x, 0, 1)
    assert not Literal(1, 0).ep((S,), x, S)
    # Without the argument promise a variable-headed chain can lie.
    f = arr(G, S)
    assert Game(1, [3]).query((S, f), app(y, x), 0, 1)
    assert not Literal(1, 3).ep((S, f), app(y, x), S)
    stats['missing_promise'] += 2


def cycles(stats):
    for depth in (0, 1, 2, 4, 8, 16):
        t = machine(depth)
        ans = cover(S, depth)
        # Check M:Z independently and type the mask at a fresh variable.
        b = Batch(1, [3], cap=1, queries=10000)
        assert b.ep((H, G), t, ans).yes
        assert b.ep((H, G), ans, S).yes
        fresh = app(lam(arr(S, lift(ans)), S), lam(S, y))
        for _ in range(depth):
            fresh = app(z, fresh)
        assert Literal(1, 3).ep((ans, H, G), fresh, S)
        assert ref['beta'](fresh, t) == mask(t, depth)
        src, dst = pair(depth)
        assert Game(1, [3], cap=1).query((), pi(G, src), 0, 1)
        root = pi(G, dst)
        check_term(root, 0, 1)
        wanted = lift(mask(advance(t, depth)[0], depth), 2)
        game = Game(1, [3], cap=1, allow=lambda ctx, u: u == wanted)
        assert game.query((), root, 0, 1)
        assert game.stats['erase'] == 1
        stats['erased'] += game.stats['erase']
        stats['machines'] += 1
        game.query.cache_clear()
        for i in range(4):
            for expected in [3] * (2*i+2) + [1, 1]:
                t, arity = advance(t, depth)
                assert arity == expected
                stats['calls'] += 1


def stream(stats):
    # C is open in g. Every occurrence of g is applied.
    c, _ = pair(1)
    square = lam(S, app(y, app(y, x)))
    body = lam(G, arr(c, app(y, square)))

    def stage(i):
        return loop(body, index=i, result=arr(G, S))

    def expand(t, k, level=0):
        v = ('v', level)
        if len(t) == 2:
            assert t != v
            return t
        op, l, r = t
        child = expand(r, k, level + (op != '@'))
        if op == '@' and l == v:
            for _ in range(k):
                child = app(v, child)
            return child
        return op, expand(l, k, level), child

    # Only reduce the generated g calls in C. Rebuild the entire telescope.
    game = Game(1, [3], cap=1, allow=lambda ctx, u: True)
    assert game.query((), pi(G, app(stage(0), x)), 0, 1)
    arg, prior = x, []
    for i in range(5):
        k = 2**i
        t = app(stage(i), arg)
        nxt = ref['beta'](square, arg)
        exposed = head(t)
        assert exposed == arr(ref['beta'](c, arg), app(stage(i+1), nxt))
        v = app(lift(arg), x)
        for _ in range(k):
            while v[0] == '@' and v[1][0] == 'lam':
                v = ref['beta'](v[1][2], v[2])
            assert v[0] == '@' and v[1] == y
            v = v[2]
        assert v == x
        src, dst = pair(k)
        assert expand(c, k) == src
        for current in (src, dst):
            whole = arr(current, app(stage(i+1), nxt))
            for domain in reversed(prior):
                whole = arr(domain, whole)
            assert game.query((), pi(G, whole), 0, 1)
        prior.append(src)
        arg = nxt
        stats['openings'] += 1


def trials(stats):
    from hunt import tables
    for n in (2, 3, 4):
        codes = tables(n)
        first = Game(n, codes, cap=1)
        second = Game(n, codes, cap=1, allow=lambda ctx, u: True)
        for a in range(1, n):
            src, dst = pair(2, ('s', a))
            use = 0
            for b, p, q in product(range(n), repeat=3):
                use |= (first.bits[a, b] & first.bits[b, 0, p] &
                        first.bits[p, 0, q] & first.bits[q, 0, 0])
            use &= first.bits[0, 0] & first.bits[0, 0, 0]
            assert first.query((), pi(G, src), 0, use) == use
            assert second.query((), pi(G, dst), 0, use) == use
            stats['tables_' + str(n)] += use.bit_count()
            stats['forced_' + str(n)] += (use & ~first.bits[a, 0]).bit_count()
        first.query.cache_clear()
        second.query.cache_clear()


if __name__ == '__main__':
    beta.MAX_NODES = 500000
    stats = Counter()
    literal_trials(stats)
    control(stats)
    cycles(stats)
    trials(stats)
    stream(stats)
    print(dict(sorted(stats.items())))
