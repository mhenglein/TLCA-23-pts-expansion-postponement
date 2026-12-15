"""Check the two-sort obstruction in notes/route-a-forced.md. No Lean required."""
from collections import Counter
from itertools import permutations, product
import json

from audit import Literal, ref
from beta import head_step, inst, lift
from checker import Batch, Decision
from loops import S, app, arr, lam, loop, pi, x


labels = (0, 1)
pairs = tuple(product(labels, repeat=2))
both = frozenset(labels)
single = tuple(frozenset((i,)) for i in labels)
profiles = tuple((c, d) for c in (*single, both) for d in (*single, both) if c <= d)


class Table:
    def __init__(self, code):
        self.code = code
        self.ax = [frozenset(j for j in labels if code >> (2*i+j) & 1) for i in labels]
        self.ru = {(i, j): frozenset(k for k in labels if code >> (4+4*i+2*j+k) & 1)
                   for i, j in pairs}
        self.functional = all(len(a) < 2 for a in (*self.ax, *self.ru.values()))

    def form(self, left, right):
        return frozenset(o for i in left for j in right for o in self.ru[i, j])

    def word(self, p, q, blocked=frozenset()):
        """Shortest failure when changing the last sort p to q. Read inside out."""
        if self.functional or p == q:
            return None
        start = self.ax[p], self.ax[q], self.ax[q], self.ax[q]
        todo = [(start, ())]
        seen = {start}

        def choices(i, k):
            return single[i] if (i, k) in blocked else single[i] | single[k]

        for (old, wanted, actual, available), path in todo:
            for i, j in pairs:
                a = self.form(single[i], old)
                b = self.form(single[j], wanted)
                if not a or not b:
                    continue
                if not self.form(choices(i, j), available):
                    return path + ((i, j),)
                for k in labels:
                    c = self.form(single[k], actual)
                    d = self.form(choices(i, k), available)
                    state = a, b, c, d
                    if c and state not in seen:
                        seen.add(state)
                        todo.append((state, path + ((i, j, k),)))
        return None

    def blocked(self):
        """Close the two possible failed directions under products and lambdas."""
        bad = set()

        def choices(i, k):
            return single[i] if (i, k) in bad else single[i] | single[k]

        def product_gap(p, q):
            return any(p in self.ru[i, j] and q in self.ru[k, l] and
                       q not in self.form(choices(i, k), choices(j, l))
                       for (i, j), (k, l) in product(pairs, repeat=2))

        for _ in labels:
            bad |= {(p, 1-p) for p in labels if product_gap(p, 1-p) or self.word(p, 1-p, bad)}
        return {p for p, _ in bad}

    def losses(self):
        """Candidate cofinal singleton sorts, allowing only finite D comparisons."""
        pool = self.blocked()
        while pool:
            done = set()

            def choices(c, d):
                # Two different ordinary labels need a smaller comparison.
                if c == d or next(iter(c)) in done:
                    return (d,)
                return single

            for _ in labels:
                for left, right in product(profiles, repeat=2):
                    if any(c != d and not c <= pool for c, d in (left, right)):
                        continue
                    source = self.form(left[0], right[0])
                    if len(source) != 1 or not source <= pool:
                        continue
                    if any(self.form(a, b) == both for a in choices(*left) for b in choices(*right)):
                        done.update(source)
            if pool == done:
                break
            pool = done
        return pool


def witness(code, p, q, word):
    """Realize a failed word, then find a historical typing of the same lambda."""
    spec = Literal(2, code)
    sorts = (S, ('s', 1))
    xs = (('v', 3), ('v', 2))
    zs = (('v', 1), x)
    # X0:0, X1:1, z0:X0, z1:X1. Stored newest first.
    ctx = (('v', 1), ('v', 1), sorts[1], sorts[0])
    terms = [*sorts, *(arr(a, b) for a in xs for b in xs)]
    n = next(t for t in terms if set(sorts) <= spec.types(ctx, t))

    def hidden(i):
        # A declaration whose subject has just sort i, but which reduces to n.
        candidates = [app(lam(sorts[i], x), n)]
        for a, z in zip(xs, zs):
            candidates.append(app(lam(arr(a, sorts[i]), app(x, lift(z))), lam(a, lift(n))))
        return next(t for t in candidates
                    if spec.types(ctx, t) == {sorts[i]} and n in ref['closure'](t))

    domains = []
    for i, j, k in word[:-1]:
        domains.append(n if i != k else xs[i] if i == j else hidden(i))
    i, j = word[-1]
    domains.append(n if i != j else xs[i])

    def bind(t, ds, constructor=pi):
        for index, a in enumerate(ds):
            t = constructor(lift(a, len(ds) - 1 - index), t)
        return t

    m = bind(lift(n, len(domains)), domains, lam)
    old = bind(sorts[p], domains)
    rigid = bind(sorts[q], domains)
    repaired = bind(sorts[q], [n if a[0] == '@' else a for a in domains])
    types = spec.types(ctx, m)
    assert old in types and rigid not in types and repaired in types
    assert repaired in ref['closure'](rigid) and not spec.sorted(ctx, rigid)
    batch = Batch(2, [code])
    for t in (old, repaired):
        assert spec.ep(ctx, m, t) and batch.ep(ctx, m, t) == Decision(1, 0, 0)
    # No ordinary judgment at rigid is asserted. This is a rejection control.
    assert not spec.ep(ctx, m, rigid) and batch.ep(ctx, m, rigid) == Decision(0, 1, 0)
    spec.types.cache_clear()


def reference(code):
    """Compare individual rule paths. Enumerate all closed sets and both orders."""
    spec = Literal(2, code)
    rules = spec.ru
    ax = [{j for a, j in spec.ax if a == i} for i in labels]
    rows = [{o for x, y, o in rules if (x, y) == ij} for ij in pairs]
    if all(len(row) <= 1 for row in ax + rows):
        return {}, set(), set()

    def nexts(y):
        return [(i, t) for i, j, t in rules if j == y]

    def allowed(i, j, bad):
        return {i} if i in bad else {i, j}

    def length(p, bad):
        # A single run for each of the first three paths. Keep every legal reply.
        q = 1 - p
        states = {(a, b, c, tuple(sorted(ax[q]))) for a, b, c in product(ax[p], ax[q], ax[q])}
        seen = set()
        depth = 0
        while states:
            succ = set()
            for a, b, c, available in states:
                def replies(inputs):
                    return {v for x, y, v in rules if x in inputs and y in available}

                for (i, aa), (j, bb) in product(nexts(a), nexts(b)):
                    if not replies(allowed(i, j, bad)):
                        return depth
                    for k, cc in nexts(c):
                        succ.add((aa, bb, cc, tuple(sorted(replies(allowed(i, k, bad))))))
            seen |= states
            states = succ - seen
            depth += 1
        return None

    failed = {p: d for p in labels if (d := length(p, set())) is not None}
    if not failed:
        return failed, set(), set()

    def closed(bad):
        for p in both - bad:
            if length(p, bad) is not None:
                return False
            for (i, j, s), (k, l, t) in product(rules, repeat=2):
                if s == p and t != p and not any(
                    v == t and a in allowed(i, k, bad) and b in allowed(j, l, bad)
                    for a, b, v in rules
                ):
                    return False
        return True

    subsets = [set(), {0}, {1}, {0, 1}]
    blocked = set.intersection(*(s for s in subsets if set(failed) <= s and closed(s)))

    def explain(p, pool, earlier):
        for (a, b, u), (c, d, v) in product(rules, repeat=2):
            if u != p or v == p:
                continue
            for left, right in product(subsets[1:], repeat=2):
                if {t for i, j, t in rules if i in left and j in right} != {p}:
                    continue

                def possible(x, y, cof):
                    return {x, y} <= cof or cof <= (pool if x == y else earlier)

                if possible(a, c, left) and possible(b, d, right):
                    return True
        return False

    # Union all viable pools. A permutation witnesses a finite comparison order.
    residual = set()
    for pool in subsets:
        if pool <= blocked:
            for order in permutations(pool):
                if all(explain(p, pool, set(order[:i])) for i, p in enumerate(order)):
                    residual |= pool
    return failed, blocked, residual


def screen():
    failures = Counter()
    residual = []
    for code in range(4096):
        table = Table(code)
        words = [(p, 1-p, w) for p in labels if (w := table.word(p, 1-p))]
        pool = table.losses()
        result = {p: len(w)-1 for p, _, w in words}, table.blocked(), pool
        assert result == reference(code), (code, result)
        if not words:
            continue
        failures['tables'] += 1
        failures['directions'] += len(words)
        failures[f"min_inner_{min(len(w)-1 for _, _, w in words)}"] += 1
        for p, q, w in words:
            witness(code, p, q, w)
        if pool:
            residual.append(code)
            failures['residual_directions'] += len(pool)
    return dict(failures), residual

ONE = ('s', 1)
N = arr(S, S)


def frame(t):
    return arr(t, ONE)


def delay(t):
    return app(lam(S, x), frame(t))


def outer(a, s):
    return arr(ONE, arr(a, s))


def subject(a):
    return lam(ONE, lam(a, N))


def expose(term, expected, length):
    """Compare every contraction with the independent beta implementation."""
    for _ in range(length):
        v = head_step(term, ref['beta'])
        assert v is not None and v == head_step(term, inst)
        term = v
    assert term == expected


def force():
    # 2169 and 3193 agree on 000,001,010,111. The latter also has 110.
    batch = Batch(2, [2169, 3193], cap=32, queries=40000)
    yes, no = Decision(3, 0, 0), Decision(0, 3, 0)
    base, exposed = loop(arr(x, S)), arr(loop(arr(x, S), 1), S)
    expose(base, exposed, 6)
    for i in range(4):
        w = loop(delay(x), i)
        expose(w, frame(loop(delay(x), i+1)), 7+2*i)
        assert batch.ep((), w, S) == yes
        assert batch.ep((), w, ONE) == no  # the subject w itself only
        assert batch.ep((), subject(w), outer(w, S)) == yes

    # The blind search over every reduct of the body type can time out.
    # Check each premise of the directed alternative explicitly.
    values = {}
    for depth in (0, 1, 2, 4, 8, 16):
        batch.clear()
        a, r = base, exposed
        for _ in range(depth):
            a, r = delay(a), frame(r)
        t = a
        for _ in range(depth):
            assert t[0] == '@' and t[2][0] == 'pi'
            expose(t, t[2], 1)
            t = t[2][1]
        assert t == base  # finish with the already checked six head steps
        assert batch.ep((), a, S) == yes and batch.ep((), a, ONE) == no
        assert batch.ep((), r, ONE) == yes
        assert batch.ep((), subject(a), outer(a, S)) == yes
        # Introduce the inner lambda under d:1, then reduce its assignment
        # from a -> 1 to r -> 1 along the checked path. Finally abstract d.
        assert batch.ep((ONE,), lam(a, N), frame(a)) == yes
        assert batch.ep((), outer(r, ONE), ONE) == yes
        if depth <= 2:
            hit = batch.ep((), subject(a), outer(r, ONE))
            assert not hit.no
            values[depth] = dict(hit.__dict__)
    return values


if __name__ == "__main__":
    counts, codes = screen()
    assert (counts["tables"], counts["directions"], len(codes)) == (72, 80, 60)
    print(json.dumps(dict(screen=counts, remaining=codes, blind_masks=force())))
