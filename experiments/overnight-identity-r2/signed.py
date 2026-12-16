"""§44. Signed constraints on decorated ordinary proofs. No typing search."""
import json
from collections import deque
from functools import cache

from check import S as e, ap, ar, check, direct, lam, pi, tower


class Bounds:
    def __init__(self):
        self.lo, self.hi, self.arrow = [], [], {}
        self.todo = deque()
        self.facts = 0

    def new(self, pair=None):
        i = len(self.lo)
        assert i < 2500
        self.lo.append({i})
        self.hi.append({i})
        if pair is not None:
            self.arrow[i] = pair
        return i

    def le(self, i, j):
        if j not in self.hi[i]:
            self.hi[i].add(j)
            self.lo[j].add(i)
            self.todo.append((i, j))
            self.facts += 1
            assert self.facts < 100000

    def parts(self, i):
        a, b = self.arrow[i]
        return a, (b,)

    def require(self, i, j):
        a, b = self.parts(i)
        c, d = self.parts(j)
        yield c, a
        yield from zip(b, d, strict=True)

    def saturate(self):
        while self.todo:
            i, j = self.todo.popleft()
            for k in list(self.lo[i]):
                self.le(k, j)
            for k in list(self.hi[j]):
                self.le(i, k)
            if i in self.arrow and j in self.arrow:
                for s, t in self.require(i, j):
                    self.le(s, t)
        for i in range(len(self.lo)):
            for j in self.hi[i]:
                assert i in self.lo[j] and self.hi[j] <= self.hi[i]
                if i in self.arrow and j in self.arrow:
                    for s, t in self.require(i, j):
                        assert t in self.hi[s]

    def shortest(self, sides):
        # A shortest directed return of odd parity, or zero when absent.
        edges = [set() for _ in self.lo]
        for i, qs in enumerate(sides):
            for q in qs:
                if q in self.arrow:
                    a, bs = self.parts(q)
                    edges[i].add((a, 1))
                    edges[i].update((b, 0) for b in bs)
        best = None
        for start in range(len(edges)):
            seen = {(start, 0)}
            q = deque([(start, 0, 0)])
            while q:
                v, parity, n = q.popleft()
                if best is not None and n + 1 >= best:
                    continue
                for w, s in edges[v]:
                    p = parity ^ s
                    if w == start and p:
                        best = n + 1
                        break
                    if (w, p) not in seen:
                        seen.add((w, p))
                        q.append((w, p, n + 1))
        assert (best is None) == even_components(edges)
        return best or 0


def even_components(edges):
    """Independent test. Find each SCC as an intersection, then colour it."""
    rev = [set() for _ in edges]
    for i, row in enumerate(edges):
        for j, s in row:
            rev[j].add((i, s))

    def reach(start, graph):
        seen, todo = {start}, [start]
        while todo:
            i = todo.pop()
            for j, _ in graph[i]:
                if j not in seen:
                    seen.add(j)
                    todo.append(j)
        return seen

    todo = set(range(len(edges)))
    while todo:
        start = min(todo)
        scc = reach(start, edges) & reach(start, rev)
        todo -= scc
        signs, queue = {start: 0}, [start]
        while queue:
            i = queue.pop()
            for j, s in edges[i]:
                if j in scc:
                    want = signs[i] ^ s
                    if j not in signs:
                        signs[j] = want
                        queue.append(j)
                    elif signs[j] != want:
                        return False
        assert signs.keys() == scc
    return True


def label(proof, share='none'):
    order = Bounds()
    names = {}

    @cache
    def free(t):
        if isinstance(t, int):
            return frozenset([t])
        if not isinstance(t, tuple):
            return frozenset()
        if t[0] == 'app':
            return free(t[1]) | free(t[2])
        tail = frozenset(i - 1 for x in t[2:] for i in free(x) if i)
        return free(t[1]) | tail

    def walk(t, context):
        if isinstance(t, int):
            i = order.new()
            order.le(context[t], i)
            return i
        key = t, tuple(context[i] for i in sorted(free(t))) if share == "free" else context
        if share != "none" and key in names:
            return names[key]
        if not isinstance(t, tuple):
            i = order.new()
        elif t[0] == "app":
            i = order.new()
            f = walk(t[1], context)
            a = walk(t[2], context)
            order.le(f, order.new((a, i)))
        else:
            tag, dom, body, *other = t
            walk(dom, context)
            x = order.new()
            b = walk(body, (x,) + context)
            if tag == "lam":
                # A body sorting only needs a fresh variable for this binder.
                walk(other[0], (order.new(),) + context)
                i = order.new((x, b))
            else:
                assert tag == "pi" and not other
                i = order.new()
        if share != "none":
            names[key] = i
        return i

    walk(proof, ())
    order.saturate()
    return order


def test(t, two=False, share='none'):
    _, d = check(t, two)
    g = label(d, share)
    return {"slots": len(g.lo), "arrows": len(g.arrow), "bounds": g.facts,
            "lower": g.shortest(g.lo), "upper": g.shortest(g.hi)}


if __name__ == "__main__":
    h = pi("T", e, ar("T", "T"))
    ident = lam("T", e, lam("x", "T", "x"))
    eta = ap(lam("f", h, ap("f", h, "f")), ident)


    poly = ap(eta, h, ident)
    rows = [
        ("poly", eta, "none", (2, 0)),
        ("twice", poly, "none", (2, 2)),
        ("projection", direct(), "none", (0, 0)),
        ("identified", direct(), "free", (5, 4)),
        ("barthe-coquand", tower("identity"), "free", (2, 2)),
        ("delay", tower("delay"), "free", (2, 2)),
    ]
    # A nontrivial even signed cycle, and a sign change making it odd.
    control = Bounds()
    x, y, stop = [control.new() for _ in range(3)]
    control.le(control.new((x, stop)), y)
    control.le(control.new((y, stop)), x)
    control.saturate()
    assert control.shortest(control.lo) == 0
    control.le(control.new((stop, y)), x)
    control.saturate()
    assert control.shortest(control.lo) == 2
    for tag, term, mode, expected in rows:
        row = test(term, tag == "delay", mode)
        assert (row["lower"], row["upper"]) == expected
        print(tag, json.dumps(row, sort_keys=True))
