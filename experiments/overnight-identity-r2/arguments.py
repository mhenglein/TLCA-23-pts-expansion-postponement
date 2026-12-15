"""Finite R derivations and controls for §§8–9. No search for an EP failure."""
from functools import cache
import json

from check import S, P, ap, ar, head, lam, lift, one_step, pi, raw, replace


@cache
def normal(t):
    # Only the small normalizing examples below. A timeout is not a negative.
    u = head(t)
    if not isinstance(u, tuple):
        return u
    return u[0], normal(u[1]), normal(u[2])


def root(t):
    k, f, a = t
    assert k == "app" and f[0] == "lam"
    return replace(f[2], 0, a)


def down(t, u):
    """Sufficient test of a forward reduction. Never use a join for this."""
    if t == u:
        return True
    if not isinstance(t, tuple):
        return False
    if isinstance(u, tuple) and t[0] == u[0]:
        if down(t[1], u[1]) and down(t[2], u[2]):
            return True
    if t[0] == "app" and isinstance(t[1], tuple) and t[1][0] == "lam":
        return down(root(t), u)
    return False


def extend(g, a):
    return (lift(a),) + tuple(map(lift, g))


# A checker in a small subtable. The main examples choose 0 on (0,0).
# The extra control also uses the other output and a mixed product rule.
AX = {(S, S), (S, P), (P, P)}
RU = {(S, S, S), (S, S, P), (S, P, S), (P, S, S)}


def checker(choices):
    used = set()

    @cache
    def infer(g, t):
        if isinstance(t, int):
            return g[t]
        if isinstance(t, str):
            s = S if t == S else P
            assert (t, s) in AX
            return s
        kind, x, y = t
        a = infer(g, x)
        if kind == "app":
            p = head(a)
            assert p[0] == "pi"
            v = infer(g, y)
            # R decreases just the domain and the argument's assignment.
            assert normal(p[1]) == normal(v)
            return replace(p[2], 0, y)
        assert a == S
        gg = extend(g, x)
        b = infer(gg, y)
        if kind == "pi":
            assert (a, b, S) in RU
            return S
        assert kind == "lam"
        if b in choices:
            used.add(b)
            new = choices[b]
            assert down(b, new)
            b = new
        # Always demand a proof of the actual introduction product's sort.
        q = infer(gg, b)
        assert (a, q, S) in RU
        return ("pi", x, b)

    return infer, used


def context(ds):
    g, names = (), ()
    infer, _ = checker({})
    for x, a in ds:
        assert x not in names
        t = raw(a, names)
        assert infer(g, t) == S
        g, names = extend(g, t), (x,) + names
    return g, names


def identity(a):
    return lam("_id", a, "_id")


def hidden():
    # Two genuinely different assignments, neither reduces to the other.
    i = ap(identity(S), S)
    a0 = ap(lam("_w", S, ar(S, "_w")), S)
    a = ar(S, i)
    assert root(raw(a0)) == normal(raw(a)) == raw(ar(S, S))
    assert normal(raw(a0)[1]) == raw(a0)[1]
    assert not down(raw(a0), raw(a)) and not down(raw(a), raw(a0))
    ds = [("v", a0), ("k0", ar(a, S))]

    def b(w):
        return ap("k0", lam("_s", S, ap(w, S)))

    return ds, a, a0, "v", b


def fixed():
    def j(z):
        return pi("X", S, pi("F", ar("X", S), pi("x1", "X", ap("F", z))))

    j0 = j("x1")
    j1 = j(ap(identity("X"), "x1"))
    assert one_step(raw(j1), raw(j0)) and normal(raw(j0)) == raw(j0)

    def b(w):
        pred = lam("_q", S, ar(S, "_q"))
        use = ap(w, "_s", S, pred, "_z", S)
        ktype = ar(ar(S, ap(identity(S), "_z")), S)
        body = pi("_k", ktype, ap("_k", lam("_d", S, use)))
        return pi("_s", j0, pi("_z", S, body))

    return [], ar(j0, j1), ar(j0, j0), identity(j0), b


def exercise(data, variable=False):
    ds, a, a0, v, b = data
    z = identity(a0)
    i = ap(lam("w", a, b("w")), v)

    def h(w, y):
        return ap(lam("_z0", ar(S, a), b(ap("_z0", b(w)))), lam("_", S, y))

    def u(w):
        return h(w, v)

    def c(w):
        if variable:
            domain = pi("_u", a, h(w, "_u"))
            body = ap("k", lam("d", S, ap("_c", v)))
            return ap(lam("_c", domain, body), "j")
        return ap(lam("_c", u(w), ap("k", lam("d", S, "_c"))), ap("j", v))

    q = ap("k", lam("d", S, ap("j", v)))
    i1 = ap(lam("w", a, c("w")), v)
    ds = ds + [("j", pi("w", a, b("w"))), ("k", ar(ar(S, i), S)),
               ("r", pi("w", a, c("w"))), ("f", ar(ar(S, i1), S))]
    g, names = context(ds)
    assert normal(raw(v, names)) == raw(v, names)

    def n(x):
        ex = ap(lam("w", a, ar(S, u("w"))), x)
        return pi("y", ex, ap("k", lam("d", S, ap("y", S))))

    def t(x):
        return ap("f", lam("d", S, ap("r", ap(z, x))))

    # Raw tests before using the R derivations.
    free = ("x",) + names
    assert down(raw(u("x"), free), raw(b(v), free))
    assert root(raw(c("x"), free)) == raw(q, free) == normal(raw(q, free))
    assert raw(c("x"), ("d",) + free) != raw(c("d"), ("d",) + free)
    assert root(raw(c("x"), ("d",) + free)) == root(raw(c("d"), ("d",) + free))
    # From the unique occurrence up, before opening any inferred type.
    def path(m):
        if not isinstance(m, tuple):
            return [()] if m == "x" else []
        fields = (("fn", "arg") if m[0] == "app" else ("domain", "body"))
        return [p + (edge,) for child, edge in zip(m[-2:], fields, strict=True)
                for p in path(child)]

    assert path(n("x")) == [("arg", "domain")]
    assert path(t("x")) == [("arg", "arg", "body", "arg")]
    assert path(c("x")) and all("domain" in p for p in path(c("x")))
    assert not path(q)
    assert normal(raw(a0, names)) == normal(raw(a, names))
    assert not down(raw(a0, names), raw(a, names))

    # Before introduction force the particular reduction in the proof.
    counts = {}
    for what, x, env, env_names in [
        ("old", "x", extend(g, raw(a, names)), free),
        ("changed", "x", extend(g, raw(a0, names)), free),
        ("supplied", v, g, names),
    ]:
        def local(m):
            return raw(m, ("d",) + env_names)

        goal = c("x") if what == "old" else q
        plan = {local(c(ap(z, x))): local(goal)}
        infer, used = checker(plan)
        assert infer(env, raw(t(x), env_names)) == S
        assert used == set(plan)
        counts[what + "_T"] = infer.cache_info().currsize

        plan = {}
        if what != "old":
            nn = ("d", "y") + env_names
            plan[raw(u(x), nn)] = raw(b(v), nn)
        infer, used = checker(plan)
        assert infer(env, raw(n(x), env_names)) == S
        assert used == set(plan)
        counts[what + "_N"] = infer.cache_info().currsize

    # Both arms of the hidden-product input, and the exact wrapper.
    for f in (n, t):
        w1 = ap(lam("x", a, ar(S, f("x"))), v)
        i2 = ap(lam("x", a, f("x")), v)
        assert root(raw(i2, names)) == raw(f(v), names)
        assert root(raw(w1, names)) == raw(ar(S, f(v)), names)
        for arm in (w1, i2):
            infer, _ = checker({})
            assert infer(g, raw(arm, names)) == S
        infer, _ = checker({})
        ext = extend(g, raw(w1, names))
        assert infer(ext, raw(lam("d", S, ap("g", S)), ("g",) + names)) == raw(
            ar(S, f(v)), ("g",) + names)
    return counts


def stacks(data):
    """Four selected stages per identity. Other annotation paths are left open."""
    ds, a, _, v, b = data
    witness = ap(lam("u", a, ar(S, b("u"))), v)
    i = ap(lam("w", a, b("w")), v)
    prefix = ds + [("g", witness), ("k", ar(ar(S, i), S)),
                   ("p", pi("X", S, ar("X", a))), ("X0", S),
                   ("eta", "X0"), ("theta", "X0")]
    env, ns = context(prefix)
    infer, _ = checker({})

    def choices(x):
        w = ap("p", "X0", x)
        op = lam("_", S, "u")
        h = ap(lam("t", ar(S, a), b(ap("t", b(w)))), op)
        hp = b(ap(op, b(w)))
        d = ap(lam("u", a, ar(S, h)), v)
        dp = ap(lam("u", a, ar(S, hp)), v)
        # Check the chosen contraction at the exact open domain.
        gg = extend(env, raw(a, ns))
        us = ("u",) + ns
        arg = infer(gg, raw(op, us))
        fun = infer(gg, raw(h[1], us))
        assert arg == fun[1] == raw(ar(S, a), us)
        assert root(raw(h, us)) == raw(hp, us)
        assert one_step(raw(d, ns), raw(dp, ns))
        assert one_step(raw(dp, ns), raw(witness, ns))  # one copy here
        for p in (d, dp, witness):
            assert infer(env, raw(p, ns)) == S
        return d, dp, witness, None

    left, right = choices("eta"), choices("theta")

    def wrap(d, m):
        return m if d is None else ap(identity(d), m)

    def make(l, r):
        op = wrap(left[l], wrap(right[r], "g"))
        return raw(ap("k", lam("d", S, ap(op, S))), ns)

    edges = 0
    for l in range(4):
        for r in range(4):
            term = make(l, r)
            assert infer(env, term) == S
            assert normal(term) == make(3, 3)
            for i, j in ((l+1, r), (l, r+1), (3, r), (l, 3)):
                if i < 4 and j < 4 and (l, r) != (i, j):
                    assert one_step(term, make(i, j))
            edges += (l < 3) + (r < 3) + (l < 2) + (r < 2)
    return {"selected_states": 16, "selected_edges": edges}


def controls():
    # A bare variable at a normal reduct cannot be assigned the expansion.
    delayed = raw(ap(identity(S), S))
    assert one_step(delayed, S) and normal(S) == S and S != delayed
    infer, _ = checker({S: delayed})
    try:
        infer((), raw(identity(S)))
    except AssertionError:
        pass
    else:
        raise AssertionError("accepted an expansion as a reduction")

    # An independent argument cannot help if the function itself changes.
    infer, _ = checker({})
    m = raw(ap("h", S), ("h",))
    g, _ = context([("h", ar(S, ap(identity(S), S)))])
    gg, _ = context([("h", ar(S, S))])
    assert infer(g, m) == delayed and infer(gg, m) == S
    # Conversely a literally dependent return still keeps the same syntax.
    for a in (S, ap(identity(S), S)):
        g, ns = context([("p", ar(S, S)), ("f", pi("u", ap(identity(S), S),
                                                  ap("p", "u"))), ("x", a)])
        assert infer(g, raw(ap("f", "x"), ns)) == raw(ap("p", "x"), ns)

    # In the same valid context the two product witnesses require
    # different choices when constructing the enclosing arrow.
    assert (S, S) in AX and (S, P) in AX
    for q in (S, P):
        assert (S, S, q) in RU       # e→e : q
        assert (S, q, S) in RU       # e→(e→e) : e
    # The two choices do not require every product rule.
    assert (P, P, P) not in RU


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    controls()
    print(json.dumps({name: {"initial": exercise(data), "variable": exercise(data, True),
                             "identities": stacks(data)}
                      for name, data in [("hidden", hidden()), ("fixed", fixed())]},
                     indent=2, sort_keys=True))
