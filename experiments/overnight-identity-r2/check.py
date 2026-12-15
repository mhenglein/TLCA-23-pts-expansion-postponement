"""Finite checks for the return graph. No negative typing inference from fuel."""
from collections import defaultdict, deque
from functools import cache, reduce
import json

# Named input DSL. The proof checker and graph use de Bruijn indices.
S, P = "0", "1"


def ar(a, b):
    return ("pi", "_", a, b)


def pi(x, a, b):
    return ("pi", x, a, b)


def lam(x, a, b):
    return ("lam", x, a, b)


def ap(f, *args):
    return reduce(lambda x, y: ("app", x, y), args, f)


def raw(t, env=()):
    if t in (S, P):
        return t
    if isinstance(t, str):
        assert t != "_"
        return env.index(t)
    if t[0] == "app":
        return ap(raw(t[1], env), raw(t[2], env))
    k, x, a, b = t
    return k, raw(a, env), raw(b, (x,) + env)


@cache
def replace(t, i, a):
    """With a=None insert a binder at i, otherwise substitute and drop it."""
    if isinstance(t, int):
        if t < i:
            return t
        if a is None:
            return t + 1
        return a if t == i else t - 1
    if isinstance(t, str):
        return t
    k, u, v = t
    left = replace(u, i, a)
    if k == "app":
        return ap(left, replace(v, i, a))
    return k, left, replace(v, i + 1, None if a is None else lift(a))


def lift(t):
    return replace(t, 0, None)


def head(t, fuel=80):
    for _ in range(fuel):
        if not isinstance(t, tuple) or t[0] != "app":
            return t
        f = head(t[1], fuel - 1)
        if not isinstance(f, tuple) or f[0] != "lam":
            return ap(f, t[2])
        t = replace(f[2], 0, t[2])
    raise RuntimeError("weak-head check inconclusive")


def equal(a, b, fuel=80):
    if a == b:
        return True
    if not fuel:
        raise RuntimeError("conversion check inconclusive")
    a, b = head(a), head(b)
    if a == b:
        return True
    if not isinstance(a, tuple) or not isinstance(b, tuple) or a[0] != b[0]:
        return False
    return all(equal(x, y, fuel - 1) for x, y in zip(a[1:], b[1:], strict=True))


def check(t, two=False, package=False):
    """Produce one D proof by inference. Every lambda stores its body's type."""
    rules = {(S, S): S}
    if two:
        rules.update({(P, S): P, (P, P): S})

    obligations = set()
    casts = {}

    @cache
    def visit(ctx, m):
        answer = infer(ctx, m)
        if package:
            obligations.add((ctx, answer[0]))
            total = 0
            if isinstance(m, tuple):
                k, a, b = m
                total = casts[ctx, a]
                if k == "app":
                    prod = head(visit(ctx, a)[0])
                    total += 2 + casts[ctx, b] + casts[ctx, prod]
                else:
                    tail = (lift(a),) + tuple(map(lift, ctx))
                    total += (2 if k == "pi" else 1) + casts[tail, b]
            casts[ctx, m] = total
        return answer

    def infer(ctx, m):
        if isinstance(m, int):
            return ctx[m], m
        if isinstance(m, str):
            assert m == S or two and m == P
            return m, m
        k, a, b = m
        u, la = visit(ctx, a)
        if k == "app":
            h = head(u)
            assert isinstance(h, tuple) and h[0] == "pi"
            v, lb = visit(ctx, b)
            if package:
                assert not two and visit(ctx, h)[0] == S
            # The extra axiom 0:1 is available in table 1563.
            assert equal(v, h[1]) or (two and b == S and equal(P, h[1]))
            return replace(h[2], 0, b), ap(la, lb)
        if package:
            obligations.add((ctx, a))  # R validity of the extended context
        tail = (lift(a),) + tuple(map(lift, ctx))
        v, lb = visit(tail, b)
        if k == "pi":
            return rules[head(u), head(v)], ("pi", la, lb)
        assert k == "lam"
        w, store = visit(tail, v)
        assert (head(u), head(w)) in rules
        return ("pi", a, v), ("lam", la, lb, store)

    ty, proof = visit((), raw(t))
    if package:
        # Freeze the finite enriched proof. Auxiliary sort checks need no
        # enrichment and do not recursively create new cast obligations.
        count = visit.cache_info().currsize
        package = False
        codes = set()
        for ctx, typ in frozenset(obligations):
            sort, code = visit(ctx, typ)
            assert head(sort) == S
            codes.add(code)
        results = [graph(code, skip_id=True) for code in codes]
        assert all(row["status"] == "PASS" for row in results)
        visit.cache_clear()
        return {"judgments": count, "prefix": 1 + casts[(), raw(t)],
                "sort_checks": len(obligations),
                "codes": len(codes), "max_rank": max(row["rank"] for row in results)}
    visit.cache_clear()
    return ty, proof


def direct():
    # X_1=H, X_2=e->e. The second requested return is R->R.
    h = pi("X", S, ar("X", "X"))
    i = lam("X", S, lam("d", "X", "d"))
    a = ar(h, h)
    r = ap("u", i, S, S)
    y = ar(r, r)
    c = pi("u", a, ar(S, S))
    d = ar(c, y)
    q1 = lam("z", h, "z")
    q2 = lam("z", c, ap("z", q1))
    body = pi("f", ar(y, S), ap("f", ap("v", lam("u", a, lam("d", S, "d")))))
    k = pi("u", a, pi("v", d, S))
    rr = lam("z", k, ap("z", q1, q2))
    b = lam("u", a, lam("v", d, body))
    g = lam("p", h, ap("p", ar(k, S), rr, b))
    return ap(g, i)


def tower(kind):
    # C018 notation. The letter o denotes its Omega.
    def pred(a):
        return ar(a, S)

    def pp(a):
        return pred(pred(a))

    u = pi("X", S, ar(ar(pp("X"), "X"), pp("X")))
    tau = lam("t", pp(u), lam("X", S, lam("f", ar(pp("X"), "X"),
              lam("p", pred("X"), ap("t", lam("w", u,
              ap("p", ap("f", ap("w", "X", "f")))))))))
    dx = ap(tau, ap("x", u, tau))
    j = pi("x", u, ar(ap("x", u, tau, "p"), ap("p", "x")))
    o = ap(tau, lam("p", pred(u), j))
    e = pi("p", pred(u), ar(ap("x", u, tau, "p"), ap("p", dx)))
    delta = lam("x", u, ar(e, S))

    def step(c):
        return lam("p", pred(u), ap(c, lam("x", u, ap("p", dx))))

    c0 = lam("p", pred(u), lam("h", j, ap("h", o, lam("x", u, ap("h", dx)))))
    if kind == "identity":
        frame = pi("k", ar(ar("T", "T"), S), ap("k", lam("d", "T", "d")))
    elif kind == "lookup":
        frame = pi("y", ar(S, "T"), pi("k", ar(ar(S, "T"), S),
                   ap("k", lam("d", S, ap("y", S)))))
    elif kind in {"dependent", "hidden"}:
        hidden = kind == "hidden"

        def result(v):
            return ar("T", ap("R", lam("s", S, v) if hidden else v))

        tail = pi("k", ar(ar(S, result("v")), S), ap("k", lam("d", S, ap("j", "v"))))
        test = ar(ar(S, "T") if hidden else "T", S)
        frame = pi("v", "T", pi("R", test, pi("j", pi("w", "T", result("w")), tail)))
    elif kind == "applied":
        def result(v):
            return ar("T", ap("R", lam("s", S, ap(v, S))))

        domain = ar(S, "T")
        tail = pi("k", ar(ar(S, result("v")), S), ap("k", lam("d", S, ap("j", "v"))))
        frame = pi("v", domain, pi("R", ar(domain, S), pi("j", pi("w", domain, result("w")), tail)))
    elif kind in {"covered", "exposed"}:
        # A lookup through a product, hidden only in the first version.
        vty = ar(S, "T")
        wty = ap(lam("b", S, ar(S, "b")), "T") if kind == "covered" else vty

        def ret(w):
            return ap("k", lam("s", S, ap(w, S)))

        tail = pi("l", ar(ar(S, ret("v")), S), ap("l", lam("d", S, ap("j", "v"))))
        frame = pi("v", wty, pi("k", ar(vty, S), pi("j", pi("w", vty, ret("w")), tail)))
    elif kind == "delay":
        frame = ar("V", ar(ap(lam("z", P, "z"), S), "T"))
    else:
        raise ValueError(kind)
    f = lam("T", S, frame)
    h0 = lam("x", u, lam("y", ap("x", u, tau, delta),
             lam("c", e, ap(f, ap("c", delta, "y", step("c"))))))
    seed = ap(c0, delta, h0, step(c0))
    return pi("V", P, seed) if kind == "delay" else seed


def under(indices):
    return {x + 1 for x in indices}


def uses(t, marks):
    """Ignore stores. Only free variables of the written expression count."""
    if isinstance(t, int):
        return t in marks
    if isinstance(t, str):
        return False
    k, a, b, *_ = t
    return uses(a, marks) or uses(b, marks if k == "app" else under(marks))


def stable(t, marks, fixed, variables):
    if not uses(t, marks):
        return True
    if isinstance(t, tuple) and t[0] == "lam":
        # A bare variable with a permanent declaration remains a variable.
        return (variables and t[1] == S and isinstance(t[2], int)
                and t[2] in (under(fixed) | {0}))
    if isinstance(t, tuple) and t[0] == "pi":
        a, b = t[1:]
        new = under(marks) | ({0} if uses(a, marks) else set())
        return (stable(a, marks, fixed, variables)
                and stable(b, new, under(fixed) | {0}, variables))
    while isinstance(t, tuple) and t[0] == "app":
        if not stable(t[2], marks, fixed, variables):
            return False
        t = t[1]
    return isinstance(t, int) and t in fixed


def lookup_body(t, env, variables):
    """Here env includes the lambda itself, and each binder's original domain."""
    n = 0
    while isinstance(t, tuple) and t[0] == "app":
        variables = (variables and isinstance(t[2], int) and t[2] < len(env)
                     and env[t[2]][1] == "pi")
        n += 1
        t = t[1]
    if not isinstance(t, int) or t >= len(env) or env[t][1] != "pi":
        return False
    decl = env[t][2]
    fixed = {i for i, (_, k, _) in enumerate(env[t+1:]) if k == "pi"}
    for _ in range(n):
        if not isinstance(decl, tuple) or decl[0] != "pi":
            return False
        decl = decl[2]
        fixed = under(fixed) | {0}
    return stable(decl, set(range(n)), fixed, variables)


def bridge(t, env):
    """One syntactic instance of the extra discharge for the applied frame."""
    # Lambda d inside the four products v, R, j, k (oldest first).
    if t != ap(2, 4) or len(env) < 5 or any(row[1] != "pi" for row in env[1:5]):
        return False

    def product(a):
        return isinstance(a, tuple) and a[0] == "pi"

    j, r, v = (env[pos][2] for pos in (2, 3, 4))
    if not (product(v) and v[1] == S and product(r) and r[2] == S and product(j)):
        return False
    b = j[2]
    if not product(b) or uses(b[1], {0}):
        return False
    tail = b[2]
    if not isinstance(tail, tuple) or tail[:2] != ("app", 2):
        return False
    fun = tail[2]
    return isinstance(fun, tuple) and fun[:3] == ("lam", S, ap(2, S))


def graph(term, *, skip_id=False, skip_lookup=False, variables=False, extra=False):
    """Compute zero-cost edges and one return edge per non-exempt lambda."""
    real, calls, refs, bodies, store = {}, {}, defaultdict(list), {}, {}
    exempt = set()

    def label(t, env):
        i = len(real)
        real[i] = ()
        if isinstance(t, int):
            if t < len(env):
                binder, _, _ = env[t]
                refs[binder].append(i)
        elif isinstance(t, tuple):
            k, a, b, *rest = t
            h = label(a, env)
            ext = env if k == "app" else ((i, k, a),) + env
            j = label(b, ext)
            real[i] = h, j
            if k == "app":
                calls[i] = h, j
            if k == "lam":
                bodies[i] = j
                store[i] = label(rest[0], ext)
                if skip_id and b == 0:
                    exempt.add(i)
                if skip_lookup and a == S and lookup_body(b, ext, variables):
                    exempt.add(i)
                if extra and a == S and bridge(b, ext):
                    exempt.add(i)
        return i

    label(term, ())
    # An edge i -> j imports j's possible lambda roots at i.
    back, roots, users = defaultdict(set), defaultdict(set), defaultdict(list)
    pending = deque()
    for i, (h, a) in calls.items():
        users[h].append((i, a))
    for lam_id in bodies:
        pending.append((lam_id, lam_id))

    def include(i, j):
        if i not in back[j]:
            back[j].add(i)
            pending.extend((i, l) for l in roots[j])

    while pending:
        i, l = pending.popleft()
        if l in roots[i]:
            continue
        roots[i].add(l)
        pending.extend((j, l) for j in back[i])
        for call, a in users[i]:
            include(call, bodies[l])
            for use in refs[l]:
                include(use, a)

    # Reconstruct all edges from the final sets. Check the constraints anew.
    deps = {i: set(pair) for i, pair in real.items()}
    for l in bodies:
        assert l in roots[l]
    for i, (h, a) in calls.items():
        for l in roots[h]:
            assert roots[bodies[l]] <= roots[i]
            deps[i].add(bodies[l])
            for use in refs[l]:
                assert roots[a] <= roots[use]
                deps[use].add(a)

    active = store.keys() - exempt

    def reach(i):
        seen = set()
        todo = [i]
        while todo:
            v = todo.pop()
            if v not in seen:
                seen.add(v)
                todo.extend(deps[v])
        return seen

    targets = {l: reach(store[l]) & active for l in active}
    remaining = set(active)
    ranks = {}
    while remaining:
        leaves = {l for l in remaining if not (targets[l] & remaining)}
        if not leaves:
            break
        for l in leaves:
            ranks[l] = 1 + max((ranks[j] for j in targets[l]), default=0)
        remaining -= leaves
    if remaining:
        # Exhibit a concrete cycle of the finite overapproximation.
        path, v = [], min(remaining)
        while v not in path:
            path.append(v)
            v = min(targets[v] & remaining)
        cycle = path[path.index(v):]
        assert all(y in targets[x] for x, y in zip(cycle, cycle[1:] + cycle[:1]))
        return {"cycle": cycle, "status": "UNKNOWN"}
    # Check a rank on every original node, not only the compressed graph.
    parents = defaultdict(set)
    for i, children in deps.items():
        for j in children:
            parents[j].add(i)
    rank = defaultdict(int)
    todo = deque(ranks.items())
    while todo:
        i, r = todo.popleft()
        if r > rank[i]:
            rank[i] = r
            todo.extend((j, r) for j in parents[i])
    assert all(rank[i] >= rank[j] for i in deps for j in deps[i])
    assert all(rank[i] > rank[store[i]] for i in active)
    return {"nodes": len(real), "stores": len(store), "exempt": len(exempt),
            "rank": rank[0], "status": "PASS"}


def one_step(a, b):
    """Positive single beta path, including internal steps."""
    if not isinstance(a, tuple):
        return False
    k, u, v = a
    if k == "app" and isinstance(u, tuple) and u[0] == "lam":
        if replace(u[2], 0, v) == b:
            return True
    if not isinstance(b, tuple) or b[0] != k:
        return False
    return ((u == b[1] and one_step(v, b[2]))
            or (v == b[2] and one_step(u, b[1])))


def run():
    if not __debug__:
        raise RuntimeError("run without -O")
    # The converter cannot create an axiom or type a product as a function.
    for bad in (ap(S, S), P, ap(lam("x", P, "x"), S)):
        try:
            check(bad)
        except AssertionError:
            continue
        raise AssertionError("invalid typing accepted")
    # Capture avoidance under nested binders.
    assert replace(("lam", S, 1), 0, 0) == ("lam", S, 1)
    assert replace(("lam", S, 2), 0, 0) == ("lam", S, 1)
    expected = pi("f", ar(ar(S, S), S), ap("f", lam("d", S, "d")))
    assert equal(raw(direct()), raw(expected))
    assert one_step(raw(tower("covered")), raw(tower("exposed")))
    # Mark transfer through a dependent product, and a rejected applied use.
    nested = ("pi", 0, ("lam", S, 1, S))
    assert not stable(nested, {0}, {0}, False)
    assert stable(nested, {0}, {0}, True)
    assert not stable(("lam", S, ap(1, S), S), {0}, {0}, True)
    data = check(tower("identity"), package=True)
    assert data == {"judgments": 6661, "prefix": 18101, "sort_checks": 5618,
                    "codes": 70, "max_rank": 1}
    data2 = check(tower("applied"), package=True)
    assert data2 == {"judgments": 6740, "prefix": 18175, "sort_checks": 5671,
                     "codes": 89, "max_rank": 1}
    rows = {}
    for kind in ("direct", "identity", "lookup", "dependent", "hidden", "applied", "covered",
                 "exposed", "delay"):
        t = direct() if kind == "direct" else tower(kind)
        two = kind == "delay"
        ty, proof = check(t, two)
        assert ty == (P if two else S)
        basic = graph(proof)
        if kind in ("direct", "delay"):
            assert basic["status"] == "PASS"
            final = basic
        else:
            assert basic["status"] == "UNKNOWN"
            final = graph(proof, skip_id=True, skip_lookup=True, variables=True)
            if kind == "applied":
                assert final["status"] == "UNKNOWN"
                final = graph(proof, skip_id=True, skip_lookup=True, variables=True, extra=True)
            if kind == "hidden":
                assert graph(proof, skip_id=True, skip_lookup=True)["status"] == "UNKNOWN"
        if kind == "covered":
            assert final["status"] == "UNKNOWN"
        else:
            assert final["status"] == "PASS" and final["rank"] == 2
        rows[kind] = {"sort": ty, "plain": basic, "tested": final}
    print(json.dumps({"status": "PASS", "summary": "Nine flow controls as expected. "
                      "A cycle alone is UNKNOWN. No general decision.",
                      "recipes": [data, data2], "rows": rows}))


if __name__ == "__main__":
    run()
