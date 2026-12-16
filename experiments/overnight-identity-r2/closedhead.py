"""§§61–62. Delayed agreement in an indexed identity and a closed operator."""
import json

from arguments import context, identity
from boundary import steps
from check import S as e, ap, ar, check, graph, lam, pi, raw, replace, tower
from predicate import G, H, M, atom, b, m, pack, ve
from returns import bind, redexes, under, weak_step
from selector import cone, tree


def make(q=ar(e, e)):
    # Reuse the C018 components of tower. Change Delta's output and remove F.
    (_, (_, (_, c, delta), h), sc) = tower("identity")
    u, body = h[2:]
    sigma, y = body[2][1], body[3]
    diag, call = y[2], y[3][2]
    assert delta == lam("x", u, ar(diag, e))
    assert body[2] == ap(sigma, delta)
    assert call == ap("c", delta, "y", call[2])
    alt = lam("x", u, ar(diag, q))
    head = lam("x", u, lam("y", ap(sigma, alt),
               lam("c", diag, ap("c", alt, "y", call[2]))))
    return ap(c, alt, head, sc)


K = make()


def head_paths(operator=K):
    _, two, sc = raw(operator)
    _, one, h = two
    _, c, delta = one
    _, pu, (_, _, (_, (_, hv, omega), plus)) = c
    assert hv == 0

    def step(d):
        # d is closed. The same plus template is used with an open predicate.
        return "lam", pu, ap(d, plus)

    assert sc == step(c)
    t = raw(operator)
    lengths = []
    for i in range(3):
        c1, h1 = step(c), replace(plus, 0, h)
        assert t == ap(c, delta, h, c1)
        for n in range(2+i):
            t = weak_step(t)
        assert t == ap(h, omega, h1, c1)
        for n in range(3+i):
            t = weak_step(t)
        assert t == ap(c1, delta, h1, step(c1))
        lengths.append(5 + 2*i)
        c, h = c1, h1
    return lengths


def tester(kind):
    def family(t):
        if kind == "original":
            return t
        if kind == "retained":
            return ap("c", t)
        assert kind == "erased"
        return ap(lam("u", e, e), t)

    def wrapped(j, t, z):
        a = family(t)
        use = (ap("p", t, z), ap(f, t, z), ap(identity(a), z), z)[j]
        return pack(a, use)

    def decl(j):
        t = ap("j", "w")
        ds = [("j", G), ("w", H), ("z", ar(e, family(t))), ("r", ar(e, e))]
        return bind(pi, ds, ap("r", wrapped(j, t, ap("z", e))))

    t = family("T")
    p = pi("T", e, ar(t, t))
    f = lam("T", e, identity(t))
    d = lam("p", p, pi("h", decl(0), b))
    n = ap(identity(e), e)
    w = ap(lam("s", e, ar(e, family("s"))), n)
    ds = ([("c", ar(e, e))] if kind == "retained" else []) + [("v", w)]
    ctx, ns = context(ds)
    val = under(ds, tree)
    val(d, ar(p, e))
    val(f, p)
    val(ve, family(n))
    assert raw(n) in cone(raw(M))
    assert raw(family(M), ns) not in cone(raw(family(n), ns))
    chain = [raw(ap(d, f), ns)] + [raw(pi("h", decl(j), b), ns) for j in range(1, 4)]
    for j, state in enumerate(chain):
        assert tree(ctx, state)[0] == e
        local = ds + ([("p", p)] if j == 0 else []) + [("h", decl(j))]
        here = under(local, tree)
        ret = wrapped(j, M, ve)
        here(atom, ret)
        here(m, ar(e, ret))
        if j < 3:
            assert chain[j+1] in steps(state)
    states = cone(chain[0])
    assert all(tree(ctx, s)[0] == e for s in states)
    if kind != "erased":
        assert states == set(chain)
        assert redexes(chain[-1]) == 0
    else:
        assert len(states) > 4
        assert raw(lam("T", e, identity(e))) in cone(raw(f))
    return len(states)


if __name__ == "__main__":
    assert __debug__
    typ, proof = check(K)
    assert typ == raw(ar(e, e))
    result = graph(proof)
    assert result["status"] == "PASS" and result["rank"] == 2
    print(json.dumps(dict(head=head_paths(), graph=result,
                          testers={k: tester(k) for k in ("original", "retained", "erased")}),
                     sort_keys=True))
