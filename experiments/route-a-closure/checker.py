"""Compute generators of reduction-only PTS assignments across a batch of tables.

A dict entry t -> bits certifies R typing at t in those systems, in a
valid context. All reducts are implicit. An uncertain bit means that
other generators may have been missed. Never take its absence as rejection.
"""
from collections import deque
from dataclasses import dataclass, field
from functools import lru_cache
from itertools import product

from beta import Limit, bounded, head, head_step, inst, joins, lift, reaches, steps


@dataclass
class Answers:
    types: dict = field(default_factory=dict)
    uncertain: int = 0

    def add(self, ty, bits):
        if bits:
            self.types[ty] = self.types.get(ty, 0) | bits

    def some(self):
        out = 0
        for bits in self.types.values():
            out |= bits
        return out


@dataclass(frozen=True)
class Decision:
    yes: int
    no: int
    unknown: int


def relations(n):
    """Bit order for a table code: Ax, then Ru, lexicographically."""
    return tuple(product(range(n), repeat=2)) + tuple(product(range(n), repeat=3))


@lru_cache(16384)
def check_term(term, depth, n):
    tag = term[0]
    if tag in ('s', 'v') and len(term) == 2:
        if type(term[1]) is int and 0 <= term[1] < (n if tag == 's' else depth):
            return
    elif tag in ('lam', 'pi', '@') and len(term) == 3:
        check_term(term[1], depth, n)
        check_term(term[2], depth + (tag != '@'), n)
        return
    raise ValueError((term, depth, n))


@lru_cache(32768)
def support(term):
    """Length of the newest context prefix needed by the raw syntax."""
    if term[0] == 'v':
        return term[1] + 1
    if term[0] == 's':
        return 0
    tag, a, b = term
    return max(support(a), support(b) - (tag != '@'))


def relevant(ctx, term):
    # Keep every lookup used directly or via another kept declaration.
    # Context validity is independently required for the full list.
    k = support(term)
    i = 0
    while i < k:
        k = max(k, i + 1 + support(ctx[i]))
        i += 1
    return ctx[:k]


class Batch:
    def __init__(self, n, codes, cap=128, queries=20000):
        self.n, self.codes = n, tuple(codes)
        facts = relations(n)
        if cap < 1 or queries < 1 or any(c < 0 or c >> len(facts) for c in self.codes):
            raise ValueError("invalid limits or table code")
        self.all = (1 << len(self.codes)) - 1
        self.cap, self.queries = cap, queries
        self.mask = {fact: sum(1 << i for i, code in enumerate(self.codes) if code >> j & 1)
                     for j, fact in enumerate(facts)}
        self.rules = {(s, t): [self.mask[s, t, u] for u in range(n)]
                      for s, t in product(range(n), repeat=2)}
        self.clear()

    def clear(self):
        self.memo = {}
        self.pending = set()
        self.ancestors = {}

    def record(self, t, u):
        # Called only on a witnessed raw beta step. Not a typing cache.
        # One ancestor suffices as a positive hint. Losing a hint is safe.
        if t != u and len(self.ancestors) < 4096:
            self.ancestors.setdefault(u, self.ancestors.get(t, t))

    def agree(self, t, u):
        # Siblings below one term are convertible, even when both heads
        # diverge. Congruence lifts those witnesses through a product.
        if self.ancestors.get(t, t) == self.ancestors.get(u, u):
            return True
        if t[0] == u[0] == 'pi':
            return self.agree(t[1], u[1]) and self.agree(t[2], u[2])
        return joins(t, u)

    def infer(self, ctx, term):
        """Internal query. The context is newest first, assumed R valid."""
        ctx = relevant(ctx, term)
        key = ctx, term
        if key in self.memo:
            return self.memo[key]
        if key in self.pending or len(self.memo) + len(self.pending) >= self.queries:
            return Answers(uncertain=self.all)
        self.pending.add(key)
        try:
            out = self._infer(ctx, term)
            self.memo[key] = out
            return out
        finally:
            self.pending.remove(key)

    def sorts(self, ctx, t):
        a = self.infer(ctx, t)
        out = Answers(uncertain=a.uncertain)
        for ty, bits in a.types.items():
            try:
                v = head(ty)
                if v[0] == 's':
                    out.add(v[1], bits)
            except Limit:
                out.uncertain |= bits
        return out

    def formation(self, domain, codomain):
        out = Answers(uncertain=domain.uncertain | codomain.uncertain)
        for s, left in domain.types.items():
            for t, right in codomain.types.items():
                for u, rule in enumerate(self.rules[s, t]):
                    out.add(('s', u), left & right & rule)
        return out

    def _infer(self, ctx, term):
        op, a, *tail = term
        out = Answers()
        if op == 's':
            for i in range(self.n):
                out.add(('s', i), self.mask[a, i])
        elif op == 'v':
            out.add(lift(ctx[a], a + 1), self.all)
        elif op == '@':
            b = tail[0]
            fn = self.infer(ctx, a)
            arg = self.infer(ctx, b)
            out.uncertain = fn.uncertain | arg.uncertain
            for fty, fbits in fn.types.items():
                remaining = fbits & arg.some()
                if not remaining:
                    continue
                try:
                    f = head(fty)
                    if f[0] != 'pi':
                        continue
                    result = bounded(inst(f[2], b))
                    for aty, abits in arg.types.items():
                        use = remaining & abits
                        if use and self.agree(aty, f[1]):
                            out.add(result, use)
                            remaining &= ~use
                except Limit:
                    out.uncertain |= remaining
        elif op == 'pi':
            d = self.sorts(ctx, a)
            if not d.types:
                return Answers(uncertain=d.uncertain)
            return self.formation(d, self.sorts((a,) + ctx, tail[0]))
        elif op == 'lam':
            d = self.sorts(ctx, a)
            if not d.types:
                return Answers(uncertain=d.uncertain)
            ext = (a,) + ctx
            body = self.infer(ext, tail[0])
            out.uncertain = d.uncertain | body.uncertain
            todo = deque(body.types.items())
            seen = {}
            while todo:
                ty, bits = todo.popleft()
                bits &= d.some() & ~seen.get(ty, 0)
                if not bits:
                    continue
                if ty not in seen and len(seen) >= self.cap:
                    out.uncertain |= bits
                    continue
                seen[ty] = seen.get(ty, 0) | bits
                form = self.formation(d, self.sorts(ext, ty))
                usable = bits & form.some()
                out.add(('pi', a, ty), usable)
                # A valid product at ty covers its entire reduction cone.
                rest = bits & ~usable
                out.uncertain |= rest & form.uncertain
                if rest:
                    try:
                        # A weak-head path can be much shorter than its
                        # level in the full graph. Still keep all siblings.
                        preferred = head_step(ty)
                        if preferred is not None:
                            self.record(ty, preferred)
                            todo.appendleft((preferred, rest))
                        for v in steps(ty):
                            if v != preferred:
                                self.record(ty, v)
                                todo.append((bounded(v), rest))
                    except Limit:
                        out.uncertain |= rest
        else:
            raise ValueError(term)
        return out

    def valid(self, ctx):
        ok, unknown = self.all, 0
        for i in range(len(ctx) - 1, -1, -1):
            check_term(ctx[i], len(ctx) - i - 1, self.n)
            d = self.sorts(ctx[i+1:], ctx[i])
            ok &= d.some()
            unknown |= d.uncertain
        return ok, unknown

    def ep(self, ctx, term, target):
        """Both historical endings. A NO needs separate ordinary evidence."""
        try:
            for t in (term, target):
                check_term(t, len(ctx), self.n)
            ok, unknown = self.valid(ctx)
            if target[0] == 's':
                # A literal sort cannot contract. Either ending must be exact.
                a = self.sorts(ctx, term)
                yes = ok & a.types.get(target[1], 0)
                unknown |= a.uncertain
            else:
                a = self.infer(ctx, term)
                d = self.sorts(ctx, target)
                unknown |= a.uncertain | d.uncertain
                yes = 0
                for ty, bits in a.types.items():
                    use = bits & ok & ~yes
                    if not use:
                        continue
                    try:
                        if ty == target:
                            yes |= use
                        elif self.agree(ty, target):
                            yes |= use & d.some()
                            if use & ~yes and reaches(ty, target, self.cap):
                                yes |= use
                    except Limit:
                        unknown |= use
        except (Limit, RecursionError):
            return Decision(0, 0, self.all)
        return Decision(yes, self.all & ~(yes | unknown), unknown & ~yes)
