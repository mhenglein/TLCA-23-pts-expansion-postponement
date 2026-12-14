"""Compare the pruned batch computation with literal finite R assignment sets."""
from functools import lru_cache
from itertools import product
import json

from challenge import check, raw, ref
from checker import Batch, Decision, relations, relevant

s, u, x, y = ('s', 0), ('s', 1), ('v', 0), ('v', 1)
prod = ('pi', s, s)
identity = ('lam', s, x)
call = ('@', ('lam', s, s), s)


class Literal:
    """One table, no weak head comparison, no pruning, full compatible closure."""
    def __init__(self, n, code):
        self.ax = {(p, q) for p, q in product(range(n), repeat=2)
                   if code & (1 << (p * n + q))}
        self.ru = {(p, q, r) for p, q, r in product(range(n), repeat=3)
                   if code & (1 << (n*n + (p * n + q) * n + r))}
        self.types = lru_cache(16000)(self._types)

    def _types(self, ctx, m):
        op, a, *tail = m
        result = set()
        if op == 's':
            result.update(('s', b) for i, b in self.ax if i == a)
        elif op == 'v':
            result.add(ref['shift'](ctx[a], a + 1))
        elif op == '@':
            for f in self.types(ctx, a):
                if f[0] == 'pi' and f[1] in self.types(ctx, tail[0]):
                    result.add(ref['beta'](f[2], tail[0]))
        elif op == 'pi':
            left = self.types(ctx, a)
            right = self.types((a,) + ctx, tail[0])
            result.update(('s', r) for p, q, r in self.ru
                          if ('s', p) in left and ('s', q) in right)
        elif op == 'lam':
            for ty in self.types((a,) + ctx, tail[0]):
                pi = ('pi', a, ty)
                if self.sorted(ctx, pi):
                    result.add(pi)
        else:
            raise ValueError(m)
        return set().union(*(ref['closure'](t) for t in result))

    def sorted(self, ctx, m):
        return any(t[0] == 's' for t in self.types(ctx, m))

    def ep(self, ctx, m, target):
        if any(not self.sorted(ctx[i+1:], c) for i, c in enumerate(ctx)):
            return False
        a = self.types(ctx, m)
        return target in a or (self.sorted(ctx, target) and bool(a & ref['closure'](target)))


def matrix():
    trials = [
        ((), s, u), ((), identity, prod), ((s,), x, call),
        ((call,), x, s), ((s,), ('lam', x, y), ('pi', x, s)),
        ((('pi', u, s),), ('@', x, prod), s),
        ((call,), ('lam', prod, y), ('pi', prod, s)),
        ((s, ('pi', s, s)), ('@', y, x), s),
        ((u,), x, u), ((s,), ('@', x, x), s),
        ((), ('pi', s, ('pi', x, x)), u),
        ((), ('lam', call, x), ('pi', s, call)),
    ]
    batch = Batch(2, range(4096))
    decisions = [batch.ep(*trial) for trial in trials]
    for i in range(4096):
        literal = Literal(2, i)
        for trial, d in zip(trials, decisions):
            expected = literal.ep(*trial)
            assert not d.unknown and bool(d.yes >> i & 1) == expected, (i, trial, d)
            assert bool(d.no >> i & 1) != expected, (i, trial, d)
        literal.types.cache_clear()
    return len(trials) * 4096


def small_terms():
    codes = (0, 1, 3, 19, 231, 1029, 2199, 4095)
    b = Batch(2, codes, queries=200000)
    ctx = (s,)
    specs = [Literal(2, c) for c in codes]
    n = 0
    for k in (1, 3, 5, 7):
        for term in raw(k, 1):
            a = b.infer(ctx, term)
            for i, spec in enumerate(specs):
                if not spec.sorted((), s):
                    continue
                assert not (a.uncertain >> i & 1), (codes[i], term)
                got = set().union(*(ref['closure'](t) for t, m in a.types.items() if m >> i & 1))
                expected = spec.types(ctx, term)
                assert got == expected, (codes[i], term, got, expected)
                n += 1
    return n


def adversarial():
    facts = relations(2)
    code = sum(1 << facts.index(f) for f in [(0,0), (0,1), (0,0,1), (1,1,1)])
    # A : 1, C : 0 only. No (1,0,_) rule. C reduces to 0, which also has
    # sort 1. Form the lambda at Pi A.0 only after reducing the body type.
    q = ((call,), ('lam', prod, y), ('pi', prod, s))
    assert Literal(2, code).ep(*q)
    assert Batch(2, [code], cap=1).ep(*q) == Decision(0, 0, 1)
    assert Batch(2, [code], cap=2).ep(*q) == Decision(1, 0, 0)
    assert Batch(2, [code], queries=1).ep(*q) == Decision(0, 0, 1)
    # Reducing either side of Pi C.C unlocks a product formation.
    # Neither resulting generator covers the other.
    facts3 = relations(3)
    rules = [(0,0), (0,1), (1,2), (0,0,0), (0,1,1), (1,0,1), (2,1,2)]
    fork = sum(1 << facts3.index(f) for f in rules)
    ctx = (('pi', call, call),)
    t = ('lam', u, y)
    batch = Batch(3, [fork])
    assert batch.valid(ctx) == (1, 0)
    answer = batch.infer(ctx, t)
    expected = {('pi', u, ('pi', a, b)) for a, b in [(call, s), (s, call)]}
    assert not answer.uncertain and set(answer.types) == expected
    assert set().union(*(ref['closure'](ty) for ty in expected)) == Literal(3, fork).types(ctx, t)
    # Keep dependencies and check even an unused, invalid declaration.
    assert relevant((x, x, s, s), x) == (x, x, s)
    assert Batch(2, [1]).ep((u,), s, s) == Decision(0, 1, 0)
    # No sort for the terminal target. An exact typing still suffices.
    assert Batch(2, [2]).ep((), s, u) == Decision(1, 0, 0)
    # Raw self-application is ill-typed here. Its loop proves nothing.
    dup = ('lam', s, ('@', x, x))
    assert Batch(1, [3]).ep((), ('@', dup, dup), s) == Decision(0, 1, 0)
    # A verified common ancestor can witness agreement below a divergent
    # head. Weak head reduction alone cannot discover this fork.
    omega = ('@', dup, dup)
    a, b = ('@', ('@', omega, s), call), ('@', ('@', omega, call), s)
    root = ('@', ('@', omega, call), call)
    assert {a, b} <= set(ref['steps'](root))
    assert ref['closure'](a) & ref['closure'](b)
    batch.clear()
    for child in (a, b):
        batch.record(root, child)
    assert batch.agree(a, b)
    # Only the final expansion succeeds.
    assert call not in Literal(1, 3).types((s,), x)
    assert Batch(1, [3]).ep((s,), x, call) == Decision(1, 0, 0)
    try:
        Batch(2, [code]).ep((), x, s)
    except ValueError:
        pass
    else:
        raise AssertionError("unbound variable admitted")


if __name__ == '__main__':
    adversarial()
    print(json.dumps(dict(beta=check(), judgments=matrix(), all_types=small_terms(),
                          status="PASS"), sort_keys=True))
