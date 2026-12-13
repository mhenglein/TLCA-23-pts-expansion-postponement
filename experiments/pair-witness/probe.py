"""C041 table filter and an independent full-beta replay on finite raw controls."""
from collections import Counter, deque
from hashlib import sha256
from itertools import product
import json
from pathlib import Path


def check(condition, detail):
    if not condition:
        raise ValueError(detail)


def classify(n, axioms, rules):
    # From a rule's result, entering its domain flips parity.
    edges = [[] for _ in range(n)]
    for p, q, r in rules:
        edges[r].extend([(p, 1), (q, 0)])
    reach = []
    for start in range(n):
        seen = {(start, 0)}
        todo = deque(seen)
        while todo:
            x, parity = todo.popleft()
            for y, flip in edges[x]:
                dest = y, parity ^ flip
                if dest not in seen:
                    seen.add(dest)
                    todo.append(dest)
        reach.append(seen)
    plain = [{x for x, _ in row} for row in reach]
    odd = {t for t in range(n) if (t, 1) in reach[t]}
    active = {t for t, u in axioms for _, q, _ in rules if u == q}
    binds = {t for t, u in axioms for p, v, r in rules
             if u == p and {r, v} <= plain[t] and t in plain[r] and t in plain[v]}
    return bool(odd & active), bool(odd & binds)


def direct(n, axioms, rules):
    # Independent transitive closure on 2n vertices and direct existential test.
    m = n * 2
    path = [[i == j for j in range(m)] for i in range(m)]
    for p, q, r in rules:
        for b in (0, 1):
            path[2*r+b][2*p+1-b] = path[2*r+b][2*q+b] = True
    for k, i, j in product(range(m), repeat=3):
        path[i][j] |= path[i][k] and path[k][j]

    def link(x, y):
        return path[2*x][2*y] or path[2*x][2*y+1]

    active = binds = False
    for t, u in axioms:
        if path[2*t][2*t+1]:
            for p, v, r in rules:
                active |= u == v
                binds |= u == p and link(t, r) and link(r, t) and link(t, v) and link(v, t)
    return active, binds


def subsets(n, arity):
    entries = list(product(range(n), repeat=arity))
    for bits in range(1 << len(entries)):
        yield {e for i, e in enumerate(entries) if bits & (1 << i)}


def tables(n):
    result = Counter()
    for axioms, rules in product(subsets(n, 2), subsets(n, 3)):
        a, b = classify(n, axioms, rules)
        check((a, b) == direct(n, axioms, rules), (axioms, rules))
        result['tables'] += 1
        result[['excluded', 'active_only', 'binder_only', 'both'][a + 2*b]] += 1
        if a or b:
            result['retained'] += 1
            multi = any(len({x[:-1] for x in group}) < len(group) for group in (axioms, rules))
            result['retained_multivalued'] += int(multi)
    return dict(result)


def fixtures():
    simple = {(0, 0, 0)}
    poly = simple | {(1, 0, 0)}
    controls = [
        (2, {(0, 1)}, simple, (False, False)),  # SignedTest.simple
        (2, {(1, 0)}, poly, (False, False)),    # ComponentTest.mixed
        (2, {(0, 1)}, poly, (False, True)),     # System F
        (1, {(0, 0)}, simple, (True, True)),    # Delay.P
        (4, {(0, 0), (0, 1), (1, 2)}, {(0, 0, 3), (2, 1, 3)}, (False, False)),
    ]
    for n, axioms, rules, expected in controls:
        check(classify(n, axioms, rules) == direct(n, axioms, rules) == expected, rules)
    return len(controls)


# Variables are zero-based indices. Only the right child of a pi or lambda binds.
def rewrite(term, visit, depth=0):
    op, x, *tail = term
    if op == 'v':
        return visit(x, depth)
    if op == 's':
        return term
    return op, rewrite(x, visit, depth), rewrite(tail[0], visit, depth + (op != '@'))


def shift(t, by, cutoff=0):
    return rewrite(t, lambda i, d: ('v', i + by if i >= d + cutoff else i))


def beta(body, arg):
    return rewrite(body, lambda i, d: shift(arg, d) if i == d else ('v', i - (i > d)))


def steps(term):
    if len(term) != 3:
        return
    op, left, right = term
    if op == '@' and left[0] == 'lam':
        yield beta(left[2], right)
    for l in steps(left):
        yield op, l, right
    for r in steps(right):
        yield op, left, r


LIMIT = 5000


def closure(term):
    seen = {term}
    todo = [term]
    while todo:
        for other in steps(todo.pop()):
            if other not in seen:
                if len(seen) >= LIMIT:
                    raise OverflowError("raw state bound")
                seen.add(other)
                todo.append(other)
    return seen


E, R = ('s', 'e'), ('s', 'r')
V0, V1, V2 = ('v', 0), ('v', 1), ('v', 2)


def replay(x):
    # Controls.lean with closed X. The endpoints are written independently.
    a = '@', ('lam', E, E), x
    i = '@', ('lam', a, ('pi', x, V1)), E
    j = 'pi', x, E
    u = '@', ('lam', a, ('pi', E, ('pi', x, V2))), E
    v = 'pi', E, i
    common = 'pi', E, j
    check(common in set(steps(u)) & set(steps(v)), 'join under binder')
    us, vs = closure(u), closure(v)
    check(u not in vs and v not in us and a not in closure(E), 'strict mismatch')
    k = 'pi', ('pi', R, v), E
    tag = '@', V1, ('lam', R, V1)
    w = '@', ('lam', k, ('pi', v, tag)), V0
    ws = closure(w)
    pairs = {(dom, body) for op, dom, body in ws if op == 'pi'}
    check(len(pairs) == len(vs), 'product coverage')
    results = set()
    for dom, body in pairs:
        check(closure(dom) & us, 'domain match')
        results.update(closure(beta(shift(body, 2, cutoff=1), V1)))
    check(results == {('@', V2, ('lam', R, V2))}, 'wrong body or capture')
    return dict(U=len(us), V=len(vs), W=len(ws), products=len(pairs), endpoints=len(results))


def main():
    check(beta(('pi', V0, ('lam', V1, V2)), V0) == ('pi', V0, ('lam', V1, V2)),
          'capture in annotation or body')
    output = dict(status='UNKNOWN', summary='No general witness decision. C041 and raw beta controls only.',
                  source_sha256=sha256(Path(__file__).read_bytes()).hexdigest(),
                  graph_controls=fixtures(), one=tables(1), two=tables(2), limit_per_closure=LIMIT)
    try:
        output['raw'] = {
            'e': replay(E),
            'redex': replay(('@', ('lam', E, E), E)),
            'binder': replay(('pi', E, ('@', ('lam', E, V0), V0))),
        }
        output['checks'] = 'PASS'
    except OverflowError:
        output['checks'] = 'UNKNOWN'
    print(json.dumps(output, sort_keys=True))


if __name__ == '__main__':
    main()
