"""§§93–99. Finite sufficient tests on syntax. A D typing is assumed."""
import json
from collections import defaultdict

from arguments import extend
from check import S as e, ap, ar, lam, pi, raw
from continuation import U, J, d, defs, diagonal, mark, omega, plus, pred, proof, sigma, step
from continuation import normal_exit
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


def modes(nodes, vs, all_beta, broad=False):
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
                        if broad:
                            link(-i, -nodes[j][2])
    return alias, fires


def survivors(nodes, vs, alias):
    """One open reduct per position, then least sets closed under supplies."""
    info, linked = {}, defaultdict(set)
    for i in reversed(nodes):
        k, a, b = nodes[i]
        if k == "ctx":
            continue
        if k == "sort":
            info[i] = set(), set()
        elif k == "var":
            info[i] = set(), {a}
        elif k == "app":
            if nodes[a][0] == "lam" and a not in info[nodes[a][2]][1]:
                # Contract the eraser after the indicated reductions in the body.
                info[i] = info[nodes[a][2]]
            else:
                info[i] = info[a][0] | info[b][0], info[a][1] | info[b][1]
        else:
            labs = info[a][0] | info[b][0]
            if k == "lam":
                labs.add(i)
            info[i] = labs, info[a][1] | (info[b][1] - {i})
    for i, (_, free) in info.items():
        for binder in free:
            for v in vs[binder]:
                linked[i].update(alias.get(v, []))
    result = {i: set(facts[0]) for i, facts in info.items()}
    changed = True
    while changed:
        changed = False
        for i, args in linked.items():
            for arg in args:
                if not result[arg] <= result[i]:
                    result[i].update(result[arg])
                    changed = True
    return result


def analyze(g, t, all_beta=False, erase="none"):
    assert erase in {"none", "root", "fields", "inside", "free", "labels"}
    assert erase not in {"free", "labels"} or all_beta
    nodes, vs, root = source(g, t)
    alias, fires = modes(nodes, vs, all_beta, erase in {"free", "labels"})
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

    # Narrow, decidable witnesses for the more general conditions in the note.
    # Keep all links in the root, exposure and copy calculations.
    def constant(x):
        k, a, b = nodes[x]
        return k == "sort" or (erase == "free" and k == "pi" and
                               constant(a) and constant(b))

    erasable = {i for i, (k, a, _) in nodes.items() if k == "app" and
                nodes[a][0] == "lam" and constant(nodes[a][2])}

    keep = survivors(nodes, vs, alias) if erase == "labels" else {}

    def inside(v):
        p = -nodes[v][2]
        if erase == "none":
            return reachable(structs, p) & ls
        out, work, seen = set(), [p], set()
        while work:
            x = work.pop()
            if erase == "labels" and x > 0:
                out.update(keep[x])
                continue
            if x in seen or x in erasable:
                continue
            seen.add(x)
            k = nodes[abs(x)][0]
            if (erase == "root" and (x > 0 or k == "lam")) or (
                    erase == "fields" and x > 0 and k in {"app", "lam"}):
                out |= reachable(structs, x) & ls
            else:
                if x in ls:
                    out.add(x)
                work.extend(structs.get(x, []))
        return out
    nxt = {v: inside(v) for v in ls}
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

    a = ap("C", diagonal(), "H", ap("K", omega, step("C")))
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
    for tag in ("root", "fields", "inside", "free"):
        result[tag] = analyze(defs(), mark(a), tag == "free", tag)
    r = ar(e, e)
    b = ap("C", diagonal(r), "H", ap("K", omega, step("C")))
    for tag in ("inside", "free"):
        result["product_" + tag] = analyze(defs(r), mark(b, r), True, tag)
    assert result["root"] == [3063, 172, 3, 96, 9, 7]
    assert result["fields"] == result["inside"] == [3063, 126, 0, 96, 0, 0]
    assert result["free"] == [3063, 177, 0, 250, 0, 0]
    assert result["product_inside"] == [3113, 185, 6, 250, 13, 10]
    assert result["product_free"] == [3113, 177, 0, 250, 0, 0]
    r = normal_exit
    b = ap("C", diagonal(r), "H", ap("K", omega, step("C")))
    for tag in ("free", "labels"):
        result["normal_" + tag] = analyze(defs(r), mark(b, r), True, tag)
    assert result["normal_free"] == [3313, 208, 6, 250, 13, 10]
    assert result["normal_labels"] == [3313, 190, 0, 250, 0, 0]

    # The open eraser leaves X. Its supplied image still contributes a lambda.
    echo = pi("X", e, ap(lam("q", e, "X"), e))
    ctx = [("h", echo)]
    sample = test(r)
    nodes, vs, _ = source(ctx, sample)
    links, _ = modes(nodes, vs, True, True)
    values = survivors(nodes, vs, links)
    domain = nodes[1][1]
    ret = nodes[domain][2]
    assert proof((), raw(echo)) == e
    assert proof(extend((), raw(echo)), raw(sample, ("h",))) == raw(ar(e, r))
    assert values[ret] == {max(i for i, (k, _, _) in nodes.items() if k == "lam")}
    return result


if __name__ == "__main__":
    print(json.dumps(controls()))
