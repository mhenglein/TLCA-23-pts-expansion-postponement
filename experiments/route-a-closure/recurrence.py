"""Look for incompatible recursive return types using synchronized products."""
from collections import Counter
from itertools import product
import json

from audit import Literal, ref
from beta import inst, lift
from checker import Batch
from functions import spine
from loops import S as E, app, arr, lam, loop, pi, x, y, z
from spines import free
from transition import BASE, CTX, Q, R, code


def post(group, graph, bit):
    return frozenset(graph[v][bit] for v in group)


def covered(graph, ready, start, bits=(0, 1)):
    # A joint product descends if at least one current presentation supplies
    # this edge. Keep ALL successors, including those which needed reduction.
    edges = {}
    todo = [start]
    while todo:
        s = todo.pop()
        if s in edges:
            continue
        ends = {post(s, graph, b) for b in bits if any(ready[v][b] for v in s)}
        edges[s] = ends
        todo.extend(ends)
    live = set(edges)
    while True:
        keep = {s for s in live if edges[s] & live}
        if keep == live:
            return start in live
        live = keep


def check_words(graph, ready, start, bits=(0, 1)):
    # Direct enumeration of words at the finite pumping bound, small n only.
    for word in product(bits, repeat=2**len(graph)-1):
        mask = 0
        for v in start:
            for i, b in enumerate(word):
                mask |= ready[v][b] << i
                v = graph[v][b]
        if mask == (1 << len(word)) - 1:
            return True
    return False


def levels(graph):
    s = frozenset({0})
    seen = set()
    while s not in seen:
        seen.add(s)
        s = post(s, graph, 0) | post(s, graph, 1)
    return seen


def acyclic(graph, ready):
    left = set(range(len(graph)))
    while left:
        smaller = {v for v in left if any(ok and t in left for t, ok in
                                         zip(graph[v], ready[v], strict=True))}
        if left == smaller:
            return False
        left = smaller
    return True


def classify(graph, ready, sets, result):
    for label, bits in (('body', (0,)), ('domain', (1,)), ('mixed', (0, 1))):
        if any(result(graph, ready, s, bits) for s in sets):
            return label
    return 'open'


def enumerate_graphs(n):
    counts = Counter()
    states = frozenset(range(n))
    for graph in product(list(product(states, repeat=2)), repeat=n):
        sets = levels(graph)
        if states != frozenset.union(*sets):
            continue
        for ready in product(list(product((0, 1), repeat=2)), repeat=n):
            if not acyclic(graph, ready):
                continue
            flag = classify(graph, ready, sets, covered)
            assert flag == classify(graph, ready, sets, check_words)
            counts[flag] += 1
            if flag != 'open' and states in sets:
                if not any(covered(graph, ready, states-{v}) for v in states):
                    counts['all_needed'] += 1
    return dict(counts)


def alternating(n):
    # U_i = 2i, V_i = 2i+1. Following the wrong direction enters the sink.
    graph, ready = [], []
    sink = 2*n
    for i in range(n):
        graph.extend(((2*i+1, sink), (sink, 2*((i+1) % n))))
        ready.extend(((i == 0, False), (False, i == 0)))
    graph.append((sink, sink))
    ready.append((False, False))
    roots = frozenset(range(0, sink, 2))
    assert n >= 2 and acyclic(graph, ready)
    assert covered(graph, ready, roots)
    assert not any(covered(graph, ready, roots, (b,)) for b in (0, 1))
    assert not any(covered(graph, ready, roots-{j}) for j in roots)
    return graph, ready


def selectors(n):
    states = [('v', n-i-1) for i in range(n)]
    sel = E
    for _ in range(n):
        sel = arr(E, sel)
        states = [lam(E, v) for v in states]
    return sel, states


def raw_control(graph, ready):
    # Realize a literal marker tree by self-application. Selector n+j
    # returns the inner domain r→P_j, selector j returns just P_j.
    n = len(graph)
    assert acyclic(graph, ready)
    sel, choices = selectors(2*n)

    def row(i, f, h):
        def child(b):
            j = graph[i][b]
            if not ready[i][b]:
                return app(f, f, choices[b*n+j])
            p = row(j, f, h)
            return arr(R, p) if b else p
        return pi(arr(child(1), E), app(x, lam(R, lift(app(h, child(0)), 2))))

    rows = [row(i, y, z) for i in range(n)]
    f = lam(E, lam(sel, app(x, *rows, *(arr(R, p) for p in rows))))
    calls = [app(f, f, s) for s in choices]
    for i in range(n):
        p = row(i, f, x)
        assert spine(calls[i]) == spine(calls[i], inst) == p
        assert spine(calls[n+i]) == spine(calls[n+i], inst) == arr(R, p)
        assert p[2][:2] == ('@', x)
        d = p[2][2]
        assert d[:2] == ('lam', R) and d[2][:2] == ('@', z)
        arg, domain = d[2][2], p[1][1]
        assert tuple(t[0] == 'pi' for t in (arg, domain)) == ready[i]
        right, left = graph[i]
        assert spine(arg) == lift(row(right, f, x), 2)
        assert spine(domain) == arr(R, row(left, f, x))
    return n


def streams(graph, ready):
    # Church selector at e. The loop returns a function from states to e.
    n = len(graph)
    assert acyclic(graph, ready)
    sel, states = selectors(n)

    def row(i, rec):
        def child(b):
            j = graph[i][b]
            return row(j, rec) if ready[i][b] else app(rec, states[j])
        return arr(child(1), child(0))

    action = lam(sel, app(x, *(row(i, y) for i in range(n))))
    result = arr(sel, E)

    def stage(depth):
        return loop(action, index=depth, result=result)

    return result, states, stage, row


def target(terms):
    # h : ΠX:e.X. Each lambda forces the corresponding return to agree
    # with the type in k's domain at its position.
    k = E
    args = []
    for t in terms:
        k = arr(arr(R, terms[0]), k)
        args.append(lam(R, app(z, lift(t, 2))))
    return pi(k, app(x, *args))


def linked(graph, ready, roots):
    ty, states, stage, row = streams(graph, ready)
    b = Batch(3, [code(BASE)], cap=32, queries=100000)
    count = 0
    for depth in (0, 1):
        here, nxt = stage(depth), stage(depth+1)
        b.clear()
        assert b.ep((), here, ty).yes and b.ep((), nxt, ty).yes
        values = []
        for i, state in enumerate(states):
            got = app(here, state)
            expected = row(i, nxt)
            assert spine(got) == expected == spine(got, inst)
            for bit in (0, 1):
                child = expected[2-bit]
                visible = ready[i][bit]
                assert (child[0] == 'pi') == visible
                # Follow this exact child. A delayed call, and only that
                # call, advances the C018 stage. The graph omits the stage.
                j = graph[i][bit]
                if visible:
                    assert child == row(j, nxt)
                else:
                    assert child == app(nxt, states[j])
                    assert spine(child) == row(j, stage(depth+2))
            assert b.ep((), got, E).yes
            assert b.ep((), expected, E).yes and b.ep((), expected, Q).yes
            values.append(expected)
            count += 1
        attempt = target([values[i] for i in roots])
        assert b.ep(CTX, attempt[1], E).yes
        for i in roots:
            b.clear()
            val = lam(R, app(y, values[i]))
            assert b.ep(CTX, val, arr(R, values[i])).yes
            # Repetition of one identical state works even in the full marker.
            good = target([values[i]] * len(roots))
            assert b.ep(CTX, good, E).yes and b.ep(CTX, good, Q).yes
    return count


def dependence():
    # In context h, k, d, the inner lambda may depend on d. Its projected
    # argument may also mention k, provided this dependence can disappear.
    lit = Literal(3, code(BASE))
    u = arr(E, E)
    v = arr(arr(x, u), E)
    k = arr(pi(R, v), E)

    def witness(t):
        return pi(k, app(x, lam(R, app(z, t))))

    erasable = app(lam(k, lift(v)), y)
    assert free(erasable, 3) == {1, 2} and spine(erasable) == v
    assert free(v, 3) == {2}
    assert all(lit.ep(CTX, witness(erasable), sort) for sort in (E, Q))
    # k in the same position can also be essential.
    a = lam(R, app(('v', 3), v))
    essential = arr(app(y, a), E)
    assert all(lit.ep((R, k) + CTX, essential, sort) for sort in (E, Q))
    assert all(1 in free(t, 3) for t in ref['closure'](essential))
    assert not any(lit.ep(CTX, witness(essential), sort) for sort in (E, Q))


def hidden_steps():
    # Six possible delays. Track h and d across the unused k binder.
    def delay(t, flag=True):
        return app(lam(E, lift(t)), E) if flag else t

    v = arr(arr(x, arr(app(y, E), delay(E))), E)
    w = lift(v, 1, 1)
    assert free(v, 2) == {0, 1} and free(w, 3) == {0, 2}
    vs, ws = ref['closure'](v), ref['closure'](w)
    lit = Literal(3, code(BASE))
    closures = []
    for m in range(64):
        k = delay(arr(delay(pi(R, v), m & 32), E), m & 16)
        a = delay(app(z, delay(w, m & 8)), m & 4)
        p = pi(k, delay(app(x, delay(lam(R, a), m & 2)), m & 1))
        assert all(lit.ep(CTX, p, sort) for sort in (E, Q))
        closures.append(ref['closure'](p))

    checks = 0
    for m, xs in enumerate(closures):
        for n, ys in enumerate(closures[:m+1]):
            joins = xs & ys
            assert joins
            for j in joins:
                if not (m & n & 15):
                    call = j[2]
                    assert call[:2] == ('@', x) and call[2][:2] == ('lam', R)
                    arg = call[2][2]
                    assert arg[:2] == ('@', z) and arg[2] in ws
                if not (m & n & 48):
                    assert j[1][0] == 'pi' and j[1][1][:2] == ('pi', R)
                    assert j[1][1][2] in vs
                checks += 1
    return checks


def run():
    dependence()
    counts = {n: enumerate_graphs(n) for n in (1, 2, 3)}
    counts['joins'] = hidden_steps()
    graph = ((0, 1), (0, 2), (1, 1))
    ready = ((False, True), (False, False), (True, False))
    assert classify(graph, ready, levels(graph), covered) == 'mixed'
    counts['raw_states'] = raw_control(graph, ready)
    for n in range(2, 13):
        alternating(n)
    # One step too late would even reject this term against itself.
    assert not covered(((0, 0),), ((False, False),), frozenset({0}))
    assert covered(((0, 0),), ((True, True),), frozenset({0}))
    counts['typed_states'] = linked(((0, 0),), ((False, False),), [0])
    for n in range(2, 5):
        counts['typed_states'] += linked(*alternating(n), list(range(0, 2*n, 2)))
    return counts


if __name__ == '__main__':
    # Limit applies only to this invocation. The default clip loses a
    # positive witness even at n = 2 when the same state appears twice.
    import beta
    beta.MAX_NODES = 320000
    print(json.dumps(run()))
