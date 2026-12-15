"""Test one forbidden unordered input pair. See notes/route-a-holes.md."""
from collections import Counter
from itertools import count, product

from audit import Literal, raw, ref
import beta
from colours import entries, sort, Thin
from hunt import tables
from loops import S, app, arr, lam, loop, pi, x, y


# Integer letters 0 and 1 will represent the two special labels.
def labels(matrix):
    # Reject empty rows and columns by a unary test before checking a pair.
    rows = [i for i, row in enumerate(matrix) if any(row)]
    cols = [j for j, col in enumerate(zip(*matrix)) if any(col)]
    gaps = [(a, b) for a in rows for b in cols if not matrix[a][b]]
    kinds = list(dict.fromkeys((matrix[a], tuple(row[b] for row in matrix))
                               for a, b in gaps))
    if len(kinds) > 2:
        return None
    left = {a: 2+a for a in rows}
    right = {b: 2+len(matrix)+b for b in cols}
    for i, (row, col) in enumerate(kinds):
        for a, b in gaps:
            if (matrix[a], tuple(r[b] for r in matrix)) == (row, col):
                left[a], right[b] = i, 1-i
    if any((not matrix[a][b]) != ({left[a], right[b]} == {0, 1})
           for a in rows for b in cols):
        return None
    return left, right


def brute(matrix):
    # Independent search. A letter on a missing edge is forced to one
    # endpoint of the hole. Give the unconstrained vertices private names.
    n = len(matrix)
    rows = [a for a in range(n) if any(matrix[a])]
    cols = [b for b in range(n) if any(r[b] for r in matrix)]
    vertices = {k for a in rows for b in cols if not matrix[a][b] for k in (a, n+b)}
    for values in product(range(2), repeat=len(vertices)):
        lab = dict(zip(sorted(vertices), values))
        colours = [lab.get(i, i+2) for i in range(2*n)]
        profile = {}
        for a, b in product(rows, cols):
            key = tuple(sorted((colours[a], colours[b+n])))
            old = matrix[a][b]
            if (key == (0, 1)) != (not old) or profile.setdefault(key, old) != old:
                break
        else:
            return True
    return False


def outputs(n, facts):
    return tuple(tuple(tuple(c for c in range(n) if (a, b, c) in facts)
                       for b in range(n)) for a in range(n))


class Gate:
    def __init__(self, n, facts):
        matrix = outputs(n, facts)
        left, right = labels(matrix)
        self.n = n
        counter = count(n)
        red, blue, spare, g, t = (next(counter) for _ in range(5))
        h0, g0, t0, w0 = (next(counter) for _ in range(4))
        self.h, self.g, self.t, self.w = map(sort, (h0, g0, t0, w0))
        self.context = self.w, self.t, self.g, self.h
        self.j = spare
        keys = [next(counter) for _ in range(max(1, max(map(len, sum(matrix, ())))))]
        self.ax = {r for r in facts if len(r) == 2} | {
            (h0, red), (g0, g), (t0, t), *((w0, k) for k in keys)}
        table = {}

        def put(a, b, c):
            for i in ((a, b), (b, a)):
                assert table.setdefault(i, c) == c

        put(red, blue, None)
        codes = [red, blue] + [next(counter) for _ in range(2*n)]
        for role, side in ((g, left), (t, right)):
            for a in range(n):
                if a in side:
                    mid = next(counter)
                    put(role, a, mid)
                    put(red, mid, codes[side[a]])
                else:
                    put(role, a, blue)

        results = {}
        for a, b in product(left, right):
            i, j = sorted((codes[left[a]], codes[right[b]]))
            choices = matrix[a][b]
            if choices:
                if (i, j) not in results:
                    results[i, j] = next(counter)
                r = results[i, j]
                put(i, j, r)
                for pos, k in enumerate(keys):
                    put(k, r, choices[pos % len(choices)])
            else:
                assert table[i, j] is None
        self.size = next(counter)
        self.rules = {(i, j): table.get((i, j), spare)
                      for i, j in product(range(self.size), repeat=2)}
        self.facts = self.ax | {(a, b, c) for (a, b), c in self.rules.items() if c is not None}
        assert {p for p, c in self.rules.items() if c is None} == {(red, blue), (blue, red)}
        live = {a for a, b in self.ax}
        assert red not in live and blue not in live
        for (a, b), c in self.rules.items():
            assert c == self.rules[b, a]
            assert c not in live or (a not in live and b not in live)
        for a, b in product(range(n), repeat=2):
            i = self.rules[red, self.rules[g, a]]
            j = self.rules[red, self.rules[t, b]]
            r = self.rules.get((i, j))
            got = {self.rules[k, r] for k in keys} if r is not None else set()
            assert got == set(matrix[a][b])

    def mark(self, m, scope=()):
        # External y:A becomes y:E(A). Only bound x:A uses x:U(E(A)).
        op, a, *rest = m
        d = len(scope)
        if op == 's':
            assert a < self.n
            return m
        if op == 'v':
            j = [k for k, flag in enumerate(scope) if flag][a]
            if scope[j] == 'free':
                return 'v', j
            return app(('v', j), ('v', d+3), ('v', d+2))
        b, = rest
        if op == '@':
            arg = lam(self.h, lam(self.g, self.mark(b, (False, False) + scope)))
            return app(self.mark(a, scope), ('v', d), arg, ('v', d+3), ('v', d+1))
        domain = pi(self.h, pi(self.g, self.mark(a, (False,)*3 + scope)))
        body = self.mark(b, (False, False, True, False) + scope)
        return op, self.w, (op, domain, (op, self.h, (op, self.t, body)))

    def core(self, m, scope):
        # After the call on w, a bare inner lambda may occur in function position.
        op, u, v = m
        assert u[:2] == ('pi', self.h) and u[2][:2] == ('pi', self.g)
        assert v[:2] == (op, self.h) and v[2][:2] == (op, self.t)
        return (op, self.erase(u[2][2], (False, False) + scope),
                self.erase(v[2][2], (False, False, True) + scope))

    def erase(self, m, scope=()):
        # Full M expressions. Handle the partial calls in their enclosing M.
        op, a, *rest = m
        d = len(scope)
        if op == 's':
            assert a < self.n
            return m
        if op == 'v':
            assert a < d and scope[a] == 'free'
            return 'v', a - scope[:a].count(False)
        if op in ('pi', 'lam'):
            assert a == self.w and rest[0][0] == op
            return self.core(rest[0], (False,) + scope)
        last, = rest
        assert last in [('v', d+2), ('v', d+1)]
        right = last[1] == d+1
        if a[0] == 'lam':
            assert a[1] == (self.t if right else self.g)
            return self.erase(a[2], (False,) + scope)
        assert a[0] == '@' and a[2] == ('v', d+3)
        q = a[1]
        if q[0] == 'lam':
            assert q[1] == self.h and q[2][:2] == ('lam', self.t if right else self.g)
            return self.erase(q[2][2], (False, False) + scope)
        if not right:
            assert q[0] == 'v' and scope[q[1]] is True
            return 'v', scope[:q[1]].count(True)
        assert q[0] == '@' and q[2][:2] == ('lam', self.h) and q[2][2][:2] == ('lam', self.g)
        fun, arg = q[1:]
        if fun[0] == 'lam':
            f = self.core(fun, scope)
        else:
            assert fun[0] == '@' and fun[2] == ('v', d)
            f = self.erase(fun[1], scope)
        return app(f, self.erase(arg[2][2], (False, False) + scope))


def matrices():
    for n in (2, 3, 4):
        count = Counter()
        for code in tables(n):
            facts = entries(n, code)
            matrix = outputs(n, facts)
            ok = labels(matrix) is not None
            assert ok == brute(matrix)
            if ok:
                gate = Gate(n, facts)
                assert n != 2 or gate.size <= 25
            count[ok] += 1
        if n == 2:
            assert count[False] == 0
        print('sorts', n, 'translated', count[True], 'outside', count[False])
    # All three-letter compatibility relations. Test both equal and
    # distinct outputs on the supported cells.
    tally = Counter()
    for bits, distinct in product(range(512), range(2)):
        matrix = tuple(tuple(((3*i+j)*distinct,) if bits >> (3*i+j) & 1 else ()
                             for j in range(3)) for i in range(3))
        ok = labels(matrix) is not None
        assert ok == brute(matrix)
        tally[distinct] += ok
    print('three-letter support tests', tally[0], tally[1], 'of 512 each')
    assert not brute(outputs(3, {(a, a, a) for a in range(3)}))
    # Equal yes/no rows but different outputs in their common live column.
    assert not brute(outputs(3, {(0, 0, 0), (1, 0, 1), (2, 1, 0)}))


def exact(gate):
    # Pass the materialized relations to the literal checker without
    # constructing a cubic-size bit mask for a quadratic-size table.
    obj = Literal(0, 0)
    obj.ax = gate.ax
    obj.ru = {f for f in gate.facts if len(f) == 3}
    return obj


def controls():
    # The false positive from delaying the check in route-a-colours.md.
    b = sort(1)
    domain = app(lam(S, x), S)
    facts = {(0, 0), (0, 1), (1, 1), (0, 0, 0), (1, 1, 1)}
    c = Gate(2, facts)
    new = exact(c)
    scope = ('free',)
    bad = c.mark(lam(domain, y), scope)
    ctx = (b,) + c.context
    assert not new.types(ctx, bad)
    assert new.types(ctx, c.mark(lam(S, y), scope))
    # C015 Reforms still fails in a target with just one gap.
    u = arr(c.h, arr(c.g, b))
    v = arr(c.h, arr(c.t, domain))
    good = arr(u, arr(c.h, arr(c.t, S)))
    assert new.sorted((), v) and new.sorted((), good)
    assert not new.types((), arr(u, v))
    assert good in new.types((v,), lam(u, y))
    # External function declaration must be translated, even though its
    # variable takes no extra arguments at lookup.
    use = c.mark(app(x, S), scope)
    assert S in new.types((c.mark(arr(S, S)),) + c.context, use)
    assert not new.types((arr(S, S),) + c.context, use)
    print('PASS domain switch and Reforms controls')


def finite():
    scope = ('free',)
    terms = [m for i in (1, 3, 5) for m in raw(i, 1)]
    terms += [app(lam(S, x), x), app(lam(S, arr(x, x)), x),
              app(lam(S, lam(S, y)), x, x), app(lam(S, pi(x, x)), S),
              pi(app(lam(S, x), S), pi(S, app(lam(S, y), S)))]
    stats = Counter()
    for code in (1, 17, 81, 273, 529, 1059, 1563, 2169, 3193, 4095):
        old = Literal(2, code)
        c = Gate(2, entries(2, code))
        new = exact(c)
        ctx = (S,)
        assert old.sorted((), S)
        for t in terms:
            v = c.mark(t, scope)
            assert c.erase(v, scope) == t
            stats['sources'] += 1
            source = ref['closure'](t)
            for r in ref['closure'](v):
                e = c.erase(r, scope)
                assert e in source
                for u in beta.steps(r):
                    assert c.erase(u, scope) in {e, *ref['steps'](e)}
                    stats['steps'] += 1
                got = {c.erase(a, scope) for a in new.types(ctx+c.context, r)}
                assert got <= old.types(ctx, e)
                if r == v:
                    assert old.types(ctx, t) == got  # finite sample only
                stats['reducts'] += 1
                stats['typed'] += bool(got)
        old.types.cache_clear()
        new.types.cache_clear()
    print('literal checks', sorted(stats.items()))


def telescope():
    domain = app(lam(S, x), S)
    # Contexts newest first. The first variable is used in a later declaration.
    cases = [((domain,), x), ((domain,), pi(x, S)),
             ((arr(y, S), x, domain), app(x, y)), ((pi(S, x), domain), app(x, y))]
    count = changed = 0
    for code in (17, 1059, 1563, 2169, 4095):
        old = Literal(2, code)
        c = Gate(2, entries(2, code))
        new = exact(c)
        for ctx, m in cases:
            if not all(old.sorted(ctx[j+1:], a) for j, a in enumerate(ctx)):
                continue
            env = ('free',) * len(ctx)
            closed = c.mark(m, env)
            for j, a in enumerate(ctx):
                closed = pi(c.mark(a, env[j+1:]), closed)
            for a in c.context:
                closed = pi(a, closed)
            assert new.sorted((), closed) == old.sorted(ctx, m)
            for v in ref['closure'](closed):
                if not new.types((), v):
                    continue
                assert new.types((), v) == {sort(c.j)}
                for a in reversed(c.context):
                    assert v[:2] == ('pi', a)
                    v = v[2]
                for j in reversed(range(len(ctx))):
                    d = c.erase(v[1], env[j+1:])
                    assert d in ref['closure'](ctx[j])
                    changed += d != ctx[j]
                    v = v[2]
                assert old.sorted(ctx, c.erase(v, env))
                count += 1
    assert changed
    print('closed products', count, 'changed declarations', changed)


def many(n):
    # c_i = i. The only multivalued entry is (0,0).
    red, blue, h, marker = range(n, n+4)
    index = range(n+4, 2*n+4)
    size = 2*n+4
    ax = {(0, 0), (h, red), (marker, index[0])}
    rules = {(i, j): {0} for i, j in product(range(size), repeat=2)}
    rules[red, blue] = rules[blue, red] = set()
    rules[0, 0] = set(range(n))
    for i, k in enumerate(index):
        rules[k, red] = rules[red, k] = {index[(i+1) % n]}
        for j in range(n):
            rules[k, j] = rules[j, k] = {0 if i == j else blue}
    ru = {(i, j, k) for (i, j), values in rules.items() for k in values}
    # U_i(A) = h → (marker_i → A), with A = X → X.
    block, d = S, sort(marker)
    for _ in range(n):
        block = arr(arr(sort(h), arr(d, arr(x, x))), block)
        d = arr(sort(h), d)
    # The normal open body itself must already need all n outputs.
    ctx = (S, arr(S, S))
    term = app(y, block)
    for drop in [None, *range(n)]:
        check = Literal(0, 0)
        check.ax, check.ru = ax, ru - {(0, 0, drop)}
        assert check.ep(ctx, term, S) == (drop is None)
        check.types.cache_clear()
    return n


def cycle():
    from checker import Batch
    from forced import Table
    from tables import Pattern, Sparse, images, minima

    # In p:0→0, X:0 take p (Πk:A. Πf:((1→A)→1). f (λd:1.k)), A=X→X.
    one = sort(1)
    a = arr(x, x)
    body = app(y, pi(a, pi(arr(arr(one, beta.lift(a)), one),
                           app(x, lam(one, ('v', 2))))))
    ctx = (arr(S, S),)
    t = loop(body)
    todo = set(beta.steps(t))
    assert todo == set(ref['steps'](t))
    u = t
    for _ in range(6):
        u = beta.head_step(u, ref['beta'])
        todo.add(u)
    assert u == beta.inst(body, loop(body, 1))

    pat = Pattern(2)
    pat.query((), ctx[0])
    pat.query(ctx, t, 0)
    pat.compact()
    generic = Sparse(pat)
    assert generic.ep(ctx, t, S).yes
    assert all(generic.ep(ctx, r, S).yes for r in sorted(todo))
    print('pattern', pat.size, 'sorts', len(pat.facts), 'facts', len(todo), 'targets')
    for n in (2, 3, 4):
        codes = tables(n)
        batch = Batch(n, codes, cap=8, queries=60000)
        first = batch.ep(ctx, t, S)
        batch.cap = 64
        batch.clear()
        ans = batch.ep(ctx, t, S)
        assert not ans.unknown and ans.yes == images(pat, batch) == first.yes
        if n == 2:
            small = minima(ans.yes)
            unique = [k for k in small if Table(k).functional]
            assert 2169 in small and 2169 not in unique
            only_multi = sum(1 for k in codes if ans.yes >> k & 1
                             and all(k & j != j for j in unique))
            print('minimal', len(small), 'functional', len(unique),
                  'require multiple outputs', only_multi)
        selected = [k for i, k in enumerate(codes) if ans.yes >> i & 1]
        b = Batch(n, selected, cap=8, queries=60000)
        for r in sorted(todo):
            assert b.ep(ctx, r, S).yes == b.all
        print('loop', n, 'first unknown', first.unknown.bit_count(),
              'sources', len(selected), 'targets', len(selected)*len(todo))
    return ctx, t


class Deep(Thin):
    def agree(self, a, b):
        return beta.joins(a, b, depth=256)


def prefixes(ctx, t):
    c = Gate(2, entries(2, 2169))
    marked = (c.mark(ctx[0]),) + c.context
    scope = ('free',)
    m = c.mark(t, scope)
    check = Deep(c, cap=6)
    count = 0
    for i in range(97):
        assert check.ep(marked, m, S).yes, (i, 'requires investigation')
        v = beta.head_step(m)
        if v is None:
            break
        assert v == beta.head_step(m, ref['beta'])
        if c.erase(v, scope) != t:
            t = beta.head_step(t)
            count += 1
            assert c.erase(v, scope) == t
        m = v
    assert (i, count) == (26, 6) and beta.head_step(t) is None
    print('marked prefixes', i+1, 'old steps', count, 'queries', len(check.memo))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('assertions required')
    controls()
    matrices()
    finite()
    telescope()
    print('individual rule deletions', sum(many(n) for n in range(2, 9)))
    ctx, t = cycle()
    saved = beta.MAX_NODES
    try:
        beta.MAX_NODES = 800000
        prefixes(ctx, t)
    finally:
        beta.MAX_NODES = saved
    print('PASS controls. Historical EP UNKNOWN.')
