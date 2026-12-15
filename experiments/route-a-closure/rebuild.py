"""Finite tests at a literal sort. The original term needs a D promise.
See notes/route-a-rebuild.md. A miss at one depth never refutes EP.
"""
from collections import Counter
from functools import cache

from active import E, probe, selector, stage
from audit import Literal
from beta import Limit, bounded, head, inst, joins, lift
from checker import Answers, Batch, relations, support
from demand import Game
from feedback import run
from loops import app, arr, lam, pi, x, y
from sealed import ONE, ROW, candidates, cut, obligation, L, G
from colours import pack


@cache
def terminal(t, d):
    for _ in range(d):
        p = head(t)
        if p[0] != 'pi':
            return None
        t = p[2]
    p = head(t)
    return p[1] if p[0] == 's' else None


def fits(a, actual, domain):
    d = 0
    while a[0] in ('lam', '@'):
        if a[0] == 'lam':
            a, d = a[2], d+1
        else:
            a, d = a[1], d-1
    if a[0] == 'v':
        return True
    if d < 0:
        return False
    p = terminal(actual, d)
    return p is not None and p == terminal(domain, d)


class Test(Batch):
    # Use ep() only at a literal. Application uses no conversion oracle.
    def _infer(self, ctx, term):
        if term[0] != '@':
            return super()._infer(ctx, term)
        _, f, a = term
        fn, arg = self.infer(ctx, f), self.infer(ctx, a)
        out = Answers(uncertain=fn.uncertain | arg.uncertain)
        for u, bits in fn.types.items():
            todo = bits & arg.some()
            if not todo:
                continue
            try:
                p = head(u)
                if p[0] != 'pi':
                    continue
                v = bounded(inst(p[2], a))
                for ty, mask in arg.types.items():
                    if todo & mask and fits(a, ty, p[1]):
                        out.add(v, todo & mask)
                        todo &= ~mask
            except Limit:
                out.uncertain |= todo
        return out


def call(l, g, i=0):
    # Close the former marker with e. A caller may reuse every component.
    return inst(stage(g, i, l), E)


def decided(q, ctx, m, s=E):
    d = q.ep(ctx, m, s)
    assert not d.unknown
    return d.yes


def rebuild():
    q = Batch(2, ROW, cap=10, queries=60000)
    p = Test(2, ROW, cap=10, queries=60000)
    game = Game(2, ROW, cap=15)
    # Matching endpoints alone do not align the domains of two products.
    wrong = pi(arr(arr(ONE, E), E), app(x, lam(E, E)))
    assert not decided(q, (), wrong)
    assert decided(p, (), wrong) & (1 << ROW.index(4095))
    g = arr(E, x)
    w = call(E, g)
    _, f, b = w
    a, = [ty for ty, bits in q.infer((), b).types.items() if bits == q.all]
    t = app(lam(a, app(lift(f), x)), b)
    assert run(t, 1) == w
    assert decided(q, (), probe(w, t)) == q.all
    assert not decided(q, (), probe(E, t))
    assert decided(p, (), probe(E, t)) == p.all  # Violates original D promise.
    for i in range(6):
        assert run(call(E, g, i), 5+2*i) == arr(E, call(E, g, i+1))
    for n in range(1, 6):
        s = cut(E, g, n)
        assert not joins(s, t)
        for m in (probe(s, t), probe(t, s)):
            assert not decided(q, (E,), m)
            assert decided(p, (E,), m) == p.all
            assert game.query((E,), m, 0, game.all) == game.all
            # Put the whole mismatch in an unused declaration.
            assert not decided(q, (m, E), E)
            assert decided(p, (m, E), E) == p.all
    print('Rebuilt copies:', len(ROW), 'tables, both orientations, depths 1-5, subjects and declarations')


def delay(m, d):
    a, states = selector(m)
    target, body = ONE, E
    for _ in range(d):
        target, body = arr(E, target), lam(E, body)
    g = lam(a, app(x, *(app(y, t) for t in states[1:]), target))

    def query(v):
        return pi(pi(E, x), app(x, arr(app(lift(v), states[0]), E), body))

    return arr(a, E), g, query, states[0]


def thresholds():
    codes = [c for c in ROW if c & (1 << relations(2).index((1, 0)))]
    stats = Counter()
    for m in range(1, 5):
        q = Batch(2, codes, cap=6, queries=60000)
        p = Test(2, codes, cap=10, queries=60000)
        game = Game(2, codes, cap=10)
        for d in range(3):
            l, g, query, start = delay(m, d)
            actual = decided(q, (), query(call(l, g)))
            assert actual == q.mask[0, 1]
            for n in range(1, m+2):
                s = cut(l, g, n)
                ans = decided(p, (l,), query(s))
                assert terminal(app(s, start), d) == (None if n < m else 1)
                if n < m:
                    assert not ans
                    stats['too early'] += actual.bit_count()
                else:
                    assert ans == actual == game.query((l,), query(s), 0, game.all)
                    stats['yes'] += ans.bit_count()
                    stats['no'] += (p.all ^ ans).bit_count()
    print('Terminal test:', dict(stats))


def generated():
    # Independent R evidence in the full table supplies the D promise.
    q = Batch(2, ROW, cap=10, queries=120000)
    p = Test(2, ROW, cap=10, queries=120000)
    full = Literal(2, 4095)
    stats = Counter()
    for l, g in [(E, arr(E, x)), (L, G)]:
        w = call(l, g)
        for nodes in (1, 3, 5, 7):
            for m in candidates(nodes, 1):
                if not support(m):
                    continue
                if not full.sorted((l,), m):
                    stats['no seed'] += 1
                    continue
                stats['subjects'] += 1
                orig = inst(m, w)
                for s in (E, ONE):
                    d = q.ep((), orig, s)
                    assert not d.unknown
                    previous = 0
                    for n in (1, 2):
                        t = inst(lift(m, 1, 1), cut(l, g, n))
                        bits = decided(p, (l,), t, s)
                        assert not (previous & ~bits or bits & ~d.yes)
                        previous = bits
                    stats['agree yes'] += (previous & d.yes).bit_count()
                    stats['agree no'] += (d.no & ~previous).bit_count()
                    stats['still open'] += (d.yes & ~previous).bit_count()
    print('Small callers:', dict(stats))


def dependent():
    code = pack(3, {(0, 0), (1, 0), (2, 2), (0, 0, 0), (0, 0, 1),
                    (2, 1, 0), (0, 1, 0), (0, 2, 0)})
    q = Batch(3, [code], cap=20, queries=40000)
    p = Test(3, [code], cap=20, queries=40000)
    a, b = (app(call(L, G, j), E) for j in (0, 1))
    assert decided(q, (), obligation(a, b))
    for n in (2, 3, 4):
        u, v = (app(cut(L, G, n-j), E) for j in (0, 1))
        assert not decided(p, (L,), u, ONE)
        assert decided(p, (L,), arr(E, v), ONE)
        assert decided(p, (L,), obligation(u, b))
    print('Dependent test:', code, 'depths 2-4')


if __name__ == '__main__':
    rebuild()
    thresholds()
    dependent()
    generated()
