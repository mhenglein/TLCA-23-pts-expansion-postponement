"""§§93–95. Finite sufficient tests on syntax. A D typing is assumed."""
import json
from collections import defaultdict

from arguments import extend
from check import S as e, ap, ar, lam, pi, raw
from continuation import U, J, d, defs, delta, mark, omega, plus, pred, proof, sigma, step
from returns import bind


def source(g, t):
    nodes = {}
    variables = defaultdict(set)

    def label(term, scope):
        i = len(nodes) + 1
        nodes[i] = None
        if isinstance(term, int):
            b = scope[term]
            nodes[i] = ("var", b, None)
            variables[b].add(i)
        elif isinstance(term, str):
            nodes[i] = ("sort", None, None)
        else:
            k, x, y = term
            a = label(x, scope)
            b = label(y, scope if k == "app" else (i,) + scope)
            nodes[i] = (k, a, b)
        return i

    names, scope = (), ()
    for name, ty in g:
        i = len(nodes) + 1
        nodes[i] = None
        nodes[i] = ("ctx", label(raw(ty, names), scope), None)
        names, scope = (name,) + names, (i,) + scope
    root = label(raw(t, names), scope)
    return nodes, variables, root


def reachable(graph, start):
    seen = set()
    work = [start]
    while work:
        x = work.pop()
        if x not in seen:
            seen.add(x)
            work.extend(graph.get(x, []))
    return seen


def modes(nodes, vs, all_beta):
    # Use -i for the calculation of P at occurrence i.
    roots, alias, fires = defaultdict(set), defaultdict(set), defaultdict(set)
    need, force = set(), set()
    for i, (k, a, b) in nodes.items():
        if k == "lam":
            roots[-i].add(-i)
            need.add(-b)
        if k in {"lam", "pi"}:
            roots[i].add(i)
        if k == "var":
            alias[-i].add(nodes[a][1])
        if k == "app" and all_beta:
            force.add(i)

    def link(x, y):
        alias[x].add(y)

    def feed(i, j):
        fires[i].add(j)
        for v in vs[abs(j)]:
            link(v, nodes[i][2])
            link(-v, -nodes[i][2])

    def size():
        return (len(need), len(force), *(sum(map(len, g.values())) for g in
                (alias, roots, fires)))

    prev = None
    while (now := size()) != prev:
        prev = now
        for i, others in list(alias.items()):
            for j in list(others):
                roots[i].update(roots[j])
                if i in force:
                    force.add(j)
                if i in need and j < 0:
                    need.add(j)
        # Every lambda body has already been seeded, including inner ones.
        for n in list(need):
            i = -n
            k, a, b = nodes[i]
            if k == "app":
                need.add(-a)
                force.add(-a)
                for j in list(roots[-a]):
                    if j < 0 or nodes[j][0] == "pi":
                        feed(i, j)
                        body = nodes[abs(j)][2]
                        link(-i, -body if j < 0 else body)
        for i in list(force):
            if i > 0 and nodes[i][0] == "app":
                a = nodes[i][1]
                force.add(a)
                for j in list(roots[a]):
                    if j > 0 and nodes[j][0] == "lam":
                        feed(i, j)
                        link(i, nodes[j][2])
    return alias, fires


def analyze(g, t, all_beta=False):
    nodes, vs, root = source(g, t)
    alias, fires = modes(nodes, vs, all_beta)
    structs, full = defaultdict(set), defaultdict(set)
    ls = set()
    for i, (k, a, b) in nodes.items():
        if k in {"lam", "pi", "app"}:
            structs[i].update([a, b])
            full[i].update([a, b])
        if k == "lam":
            ls.add(i)
            structs[-i].update([a, -b])
        if k == "var":
            full[i].add(nodes[a][1])
            full[i].update(alias[i])
    for i, successors in alias.items():
        structs[i].update(successors)

    nxt = {v: reachable(structs, -nodes[v][2]) & ls for v in ls}
    nxt[0] = reachable(structs, root) & ls
    seen = reachable(nxt, 0) - {0}
    cyclic = {x for x in seen if any(x in reachable(nxt, y) for y in nxt[x])}

    # Include all arguments from substitutions and declaration references.
    targets = fires.keys() | cyclic
    graph = {i: reachable(full, nodes[i][2]) & targets for i in fires}
    live = {i for i in graph if reachable(graph, i) & cyclic}
    loops = {x for x in live if any(x in reachable(graph, y) for y in graph[x])}
    return [len(nodes), len(seen), len(cyclic), len(fires), len(live), len(loops)]


def seed():
    def diag(x):
        return pi("p", pred(U), ar(ap(sigma(x), "p"), ap("p", d(x))))

    aim = lam("x", U, pred(diag("x")))
    frame = pi("k", pred(ar("v", "v")), ap("k", lam("x", "v", "x")))
    f = lam("v", e, frame)

    def call(c, h):
        return ap(c, aim, h, step(c))

    c = lam("p", pred(U), lam("h", J("p"), ap("h", omega, plus("h"))))
    h = bind(lam, [("x", U), ("y", ap(sigma("x"), aim)), ("c", diag("x"))],
             ap(f, call("c", "y")))
    return call(c, h)


def controls():
    t = seed()
    hh = pi("x", e, "x")
    g = [("h", hh)]
    tiny = pi("k", pred(pred(e)), ap("k", lam("z", e, ap("h", e))))

    def test(a):
        return lam("d", e, ap("h", a))

    a = ap("C", delta, "H", ap("K", omega, step("C")))
    # Check positive R witnesses independently of flow. See continuation.py
    # for the §82 context and mark(a), including the optional exit.
    assert proof((), raw(t)) == e and proof((), raw(hh)) == e
    assert proof((), raw(lam("x", t, "x"))) == raw(ar(t, t))
    for target in (tiny, ar(t, tiny)):
        assert proof(extend((), raw(hh)), raw(test(target), ("h",))) == raw(
            ar(e, target), ("h",))
    cases = [
        ("short", g, test(tiny), True, [21, 2, 1, 2, 1, 0]),
        ("loop", [], lam("x", t, "x"), False, [2431, 156, 0, 65, 0, 0]),
        ("broad", [], lam("x", t, "x"), True, [2431, 156, 1, 207, 7, 4]),
        ("both", g, test(ar(t, tiny)), False, [2451, 157, 1, 67, 1, 0]),
        ("first", defs(), mark(a), False, [3063, 174, 6, 96, 9, 7]),
    ]
    result = {}
    for name, ctx, target, broad, expected in cases:
        value = analyze(ctx, target, broad)
        assert value == expected, (name, value)
        result[name] = value
    return result


if __name__ == "__main__":
    print(json.dumps(controls()))
