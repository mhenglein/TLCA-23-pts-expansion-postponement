"""Route A. Search all images of one finite typing table at a time.

Run with Python 3.12 (assertions on). Closed terms, fixed literal target 0.
Only use the necessary-condition calculation with an ordinary typing promise.
Generic replays use the existing R checker, including its UNKNOWN outcome.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import product

from beta import Limit, bounded, head, inst, lift, steps
from challenge import ref
from checker import Answers, Batch, Decision, check_term, relations
from demand import output, split
from hunt import operators, tables
from loops import S, app, arr, lam, loop, pi, x, y


@lru_cache(8192)
def normal(t):
    u = head(t)
    return u if len(u) == 2 else bounded((u[0], normal(u[1]), normal(u[2])))


class Pattern:
    """Fresh sorts start after the written literals. No memoized sort choices."""
    def __init__(self, fixed, reduce_type=normal):
        self.fixed = self.size = fixed
        self.reduce_type = reduce_type
        self.facts = []
        self.calls = 0

    def fresh(self):
        self.size += 1
        return self.size - 1

    def query(self, ctx, term, goal=None):
        # None = some sort, int = fixed sort, term = given conversion class.
        self.calls += 1
        if self.calls > 200000:
            raise Limit('queries')
        scope, leaf, path = split(ctx, term)
        op, a, *tail = leaf
        if op == 'v':
            u = lift(scope[a], a + 1)
        else:
            c = self.fresh() if goal is None else output(path, goal)
            if op == 's':
                self.facts.append((a, c))
            else:
                assert op == 'pi'
                p = self.query(scope, a)
                q = self.query((a,) + scope, tail[0])
                self.facts.append((p, q, c))
            u = ('s', c)
        for tag, b in reversed(path):
            if tag == '@':
                f = head(u)
                assert f[0] == 'pi'
                self.query(scope, b, f[1])
                u = bounded(inst(f[2], b))
            else:
                assert tag == 'lam' and b == scope[0]
                w = self.reduce_type(u)
                p = self.query(scope[1:], b)
                q = self.query(scope, w)
                self.facts.append((p, q, self.fresh()))
                scope, u = scope[1:], pi(b, w)
        if not isinstance(goal, tuple):
            t = head(u)
            assert t[0] == 's' and goal in (None, t[1])
            return t[1]

    def compact(self):
        # Fold disjoint copies of the same facts, up to renaming fresh sorts.
        blocks = {}
        for fact in self.facts:
            block = {fact}
            for i in fact:
                if i >= self.fixed and i in blocks:
                    block.update(blocks[i])
            for row in block:
                for i in row:
                    if i >= self.fixed:
                        blocks[i] = block
        seen, shapes, out = set(), set(), []
        for fact in self.facts:
            if fact in seen:
                continue
            block = next((blocks[i] for i in fact if i >= self.fixed), {fact})
            seen.update(block)
            labels = sorted({i for f in block for i in f if i >= self.fixed})
            code = dict(zip(labels, range(self.fixed, self.fixed + len(labels))))
            shape = frozenset(tuple(code.get(i, i) for i in f) for f in block)
            if shape not in shapes:
                shapes.add(shape)
                out.extend(sorted(block))
        labels = sorted({i for f in out for i in f if i >= self.fixed})
        self.size = self.fixed + len(labels)
        code = dict(zip(labels, range(self.fixed, self.size)))
        self.facts = [tuple(code.get(i, i) for i in f) for f in out]


class Sparse(Batch):
    """Run the generator checker without allocating the cubic rule table."""
    def __init__(self, pattern, cap=64):
        self.n, self.all = pattern.size, 1
        self.cap, self.queries = cap, 60000
        self.ax, self.ru = defaultdict(dict), defaultdict(list)
        for f in pattern.facts:
            if len(f) == 2:
                self.ax[f[0]][('s', f[1])] = 1
            else:
                self.ru[f[0], f[1]].append(f[2])
        self.clear()

    def _infer(self, ctx, term):
        if term[0] == 's':
            return Answers(dict(self.ax[term[1]]))
        return super()._infer(ctx, term)

    def formation(self, domain, codomain):
        out = Answers(uncertain=domain.uncertain | codomain.uncertain)
        for (p, q), us in self.ru.items():
            if p in domain.types and q in codomain.types:
                for u in us:
                    out.add(('s', u), 1)
        return out


def images(pat, batch):
    """Check whether the free sorts can be mapped into each table, fixing literals.

    Eliminate fresh sorts by message passing on the incidence forest. Check
    this shape on every input. A fact containing only literals is a singleton.
    """
    inc = defaultdict(list)
    for j, row in enumerate(pat.facts):
        for v in row:
            if v >= pat.fixed:
                inc[v].append(j)
    visited = set()

    def project(j, parent=None):
        assert j not in visited
        visited.add(j)
        row = pat.facts[j]
        free = [v for v in row if v >= pat.fixed]
        assert len(set(free)) == len(free)
        children = {v: [project(k, v) for k in inc[v] if k != j]
                    for v in free if v != parent}
        answer = [0] * batch.n
        for vals in product(range(batch.n), repeat=len(free)):
            env = dict(zip(free, vals))
            use = batch.mask[tuple(env.get(v, v) for v in row)]
            for v, masks in children.items():
                for m in masks:
                    use &= m[env[v]]
            answer[env.get(parent, 0)] |= use
        return answer

    hits = batch.all
    for j in range(len(pat.facts)):
        if j not in visited:
            hits &= project(j)[0]
    return hits


def minima(mask):
    # Enumerate by increasing binary code. Strict submasks are always smaller.
    found = []
    while mask:
        bit = mask & -mask
        mask -= bit
        code = bit.bit_length() - 1
        if not any((k & code) == k for k in found):
            found.append(code)
    return found


B = ('s', 1)


def controls():
    from audit import Literal
    # Two different queries, not a beta step. A greedy support is unsound.
    codes = range(4096)
    batch = Batch(2, codes)
    a = arr(S, S)
    first = batch.ep((), a, S).yes
    other = batch.ep((), S, S).yes
    supports = minima(first)
    assert other >> supports[0] & 1 and any(not (other >> k & 1) for k in supports)
    # The declaration of k can reduce before introducing d.
    c = app(lam(S, S), S)
    t = app(lam(c, app(lam(a, y), lam(S, x))), S)
    raw = Pattern(2, lambda u: u)
    reduced = Pattern(2)
    for p in (raw, reduced):
        p.query((), t, 0)
        p.compact()
    exact = sum(1 << i for i in codes if Literal(2, i).ep((), t, S))
    assert exact == images(reduced, batch) == batch.ep((), t, S).yes
    lost = exact & ~images(raw, batch)
    assert lost >> 2083 & 1 and lost.bit_count() == 60
    assert Batch(2, [2083], cap=1).ep((), t, S) == Decision(0, 0, 1)
    print('control', supports, 'literal', exact.bit_count(), 'missed', lost.bit_count())


def seeds():
    for name, body in operators(2):
        yield 2, name, loop(body)
    # Require extra written sorts, including an annotation and an argument.
    c, d = ('s', 2), ('s', 3)
    yield 3, 'three', loop(arr(B, arr(c, x)))
    yield 4, 'four', loop(app(lam(c, arr(B, y)), d))


def check_seeds():
    from beta import head_step
    batches = {n: Batch(n, tables(n), cap=64, queries=60000) for n in (2, 3, 4)}
    trials = typed = direct = prefixes = small = 0
    for fixed, name, t in seeds():
        check_term(t, 0, fixed)
        pat = Pattern(fixed)
        pat.query((), t, 0)
        pat.compact()
        generic = Sparse(pat)
        assert generic.ep((), t, S).yes, name
        changes = set(steps(t))
        assert changes == set(ref['steps'](t))
        direct += len(changes)
        v = t
        for _ in range(6):
            v = head_step(v, ref['beta'])
            changes.add(v)
            prefixes += 1
        for u in sorted(changes):
            assert generic.ep((), u, S).yes, (name, 'needs review')
        sizes = []
        for n in range(fixed, 5):
            batch = batches[n]
            want = images(pat, batch)
            q = batch.ep((), t, S)
            assert not q.unknown and q.yes == want, (n, name)
            trials += len(batch.codes)
            typed += want.bit_count()
            sizes.append(want.bit_count())
            if n == 2:
                keep = minima(want)
                small += len(keep)
                assert all(bool(want >> i & 1) == any(i & k == k for k in keep)
                           for i in batch.codes)
                minimal = Batch(n, keep, cap=64, queries=60000)
                for u in sorted(changes):
                    assert minimal.ep((), u, S).yes == minimal.all, name
                sizes.append(('minima', len(keep)))
        print(name, 'generic', pat.size, len(pat.facts), 'typed', sizes)
    print('source checks', trials, 'typed', typed, 'minima', small,
          'direct', direct, 'prefixes', prefixes)


def probe(t):
    # Pi k:t. Pi f:(t -> 1). Pi w:1. f ((lambda d:1.k) w)
    return pi(t, pi(arr(t, B), pi(B, app(y, app(lam(B, ('v', 3)), x)))))


def reachable(facts):
    right = {f[1] for f in facts if len(f) == 2 and f[0] == 0}
    seen = {0}
    while True:
        new = {f[2] for f in facts if len(f) == 3 and f[0] in seen and f[1] in right}
        if new <= seen:
            return seen
        seen |= new


def probe_mask(batch, t):
    # Invert the three products. T's sort is forced to 0. The lambda body
    # needs a sort from the directed graph, independent of f and w.
    pat = Pattern(2)
    pat.query((), t, 0)
    pat.compact()
    assert Sparse(pat).ep((), t, S).yes
    assert batch.n == 2 and batch.codes == tuple(range(4096))
    base = images(pat, batch)
    allowed = 0
    for code in batch.codes:
        if not base >> code & 1:
            continue
        facts = {f for j, f in enumerate(relations(2)) if code >> j & 1}
        ax = {f[1] for f in facts if len(f) == 2 and f[0] == 1}

        def form(a, b):
            return {f[2] for f in facts if len(f) == 3 and f[0] in a and f[1] in b}

        if form(ax, reachable(facts)) and 0 in form({0}, form(form({0}, ax), form(ax, {1}))):
            allowed |= 1 << code
    return allowed


def branching():
    # X -> X. A false positive if the self-dependent 4 is accepted.
    from demand import code_for
    a = arr(x, x)
    facts = {(0, 0), (0, 0, 0), (0, 0, 1), (0, 1, 2), (2, 1, 3), (4, 4, 4)}
    labels = {0}
    while True:
        add = {r for p, q, r in (f for f in facts if len(f) == 3)
               if p in labels and q in labels} - labels
        if not add:
            break
        labels |= add
    assert labels == {0, 1, 2, 3}
    batch = Batch(5, [code_for(5, facts)])
    ts = [loop(a, i) for i in range(4)]
    for u, v in zip(ts, ts[1:]):
        assert head(u) == arr(v, v)
    # Separate finite cuts on the two branches.
    v = arr(arr(ts[2], arr(ts[3], ts[3])), arr(ts[2], ts[2]))
    assert batch.ep((), v, ('s', 3)).yes
    print('branching labels', sorted(labels), 'unfounded cycle', 4)


def streams(limit=8):
    from beta import head_step
    from demand import code_for
    a = arr(x, S)
    t = loop(a)
    source = probe(t)
    check_term(source, 0, 2)
    # Prescribe zero or one opening, independent of the table.
    batch = Batch(2, range(4096), cap=64, queries=60000)
    masks = []
    for policy in (lambda u: u, lambda u: head(u) if u == t else normal(u)):
        p = Pattern(2, policy)
        p.query((), source, 0)
        p.compact()
        assert Sparse(p).ep((), source, S).yes
        masks.append(images(p, batch))
    q = batch.ep((), source, S)
    assert masks[0] == Batch(2, range(4096), cap=1).ep((), source, S).yes
    assert masks[0] | masks[1] == q.yes == probe_mask(batch, t)
    assert not q.unknown & q.yes
    assert (masks[1] & ~masks[0]) >> 2169 & 1
    print('stream scripts', [m.bit_count() for m in masks], 'observed',
          q.yes.bit_count(), 'raw unknown', q.unknown.bit_count(),
          'outside necessary mask', len(batch.codes) - q.yes.bit_count())

    # Independently replay each head path used for k's assignment reduction.
    checks = 0
    for n in range(1, limit + 1):
        path = [0, *range(2, n + 1), 1]
        chain = {(p, 0, r) for p, r in zip(path, path[1:])}
        facts = {(0, 0), (1, 1), (0, 0, 0), (0, 1, 0), (1, 1, 1)} | chain
        assert 1 in reachable(facts)
        for edge in chain:
            assert 1 not in reachable(facts - {edge})
            checks += 1
        v = loop(a, n - 1)
        for _ in range(6 + 2 * (n - 1)):
            v = head_step(v, ref['beta'])
        assert v == head(loop(a, n - 1)) == arr(loop(a, n), S)
        opened = v
        for _ in range(n - 1):
            opened = arr(opened, S)

        class Guided(Batch):
            used = False

            # Only narrow this positive replay at the one occurrence of k.
            def _infer(self, ctx, term):
                if term == ('v', 3) and ctx == (B, B, arr(t, B), t):
                    assert super()._infer(ctx, term).types == {t: 1}
                    self.used = True
                    return Answers({opened: 1})
                return super()._infer(ctx, term)

        check = Guided(n + 1, [code_for(n + 1, facts)], cap=64, queries=60000)
        assert check.ep((), opened, B).yes, n
        assert check.ep((), source, S).yes and check.used, n
        after = pi(t, pi(arr(t, B), pi(B, app(y, ('v', 2)))))
        assert after in set(ref['steps'](source))
        assert check.ep((), after, S).yes
    print('chain lengths 1 through', limit, 'deleted edges', checks)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('assertions required')
    controls()
    check_seeds()
    branching()
    streams()
    print('PASS checks. General EP UNKNOWN.')
