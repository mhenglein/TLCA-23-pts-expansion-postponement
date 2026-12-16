"""§49. One occurrence in a fixed declaration. Positive controls only."""
import json

from arguments import context, identity, normal
from boundary import steps
from check import S as e, ap, ar, lam, pi, raw, replace
from fixed import down
from marked import count
from returns import H, I, bind, redexes, under, weak_step
from selector import tree


B = pi("T", e, ar(ar("T", e), ar("T", e)))
G = ar(H, e)
Z = [("j", ar(e, e)), ("w", e)]
A = ap("j", "w")
V = ar(e, A)
K = bind(pi, Z, ar(V, e))
call = lam("k", K, ap("k", identity(e), "t", "v"))


def rho(arg):
    return lam("T", e, lam("f", ar("T", e), lam("y", "T", ap("f", arg))))


def jtype(r):
    return pi("l", ar(B, e), ap("l", r))


def end(t, y):
    return pi("b", ar(t, e), ap("b", y))


def view(second=False):
    m = ar(e, end(A, ap("u", e)))
    f = lam("u", V, ar(m, e) if second else m)
    v = bind(lam, Z, lam("z", V, ap("r", V, f, "z")))
    return lam("r", B, pi("s", ar(K, e), ap("s", v)))


L1, L2 = view(), view(True)
OPEN = rho(ap("p", "T", "y"))
START = rho(ap(I, "T", "y"))
OLD = rho(ap(identity("T"), "y"))
NEW = rho("y")
atom = ap("h", L1, call, e)
small = lam("d", e, atom)
body = ap("h", L2, call, small)
g = lam("p", H, pi("h", jtype(OPEN), body))


def first(t):
    n = 0
    while not (isinstance(t, tuple) and t[0] == "pi"):
        t = weak_step(t)
        n += 1
        assert t is not None and n < 100
    return t, n


def run(y):
    delta = [("t", e), ("v", ar(e, y))]
    base, ns = context(delta)
    use = under(delta, tree)
    use(call, ar(K, e))
    assert redexes(raw(call, ns)) == 0
    assert [count(raw(call, ns), i) for i in range(2)] == [1, 1]
    assert all(redexes(raw(l)) == 0 for l in (L1, L2))
    for l in (L1, L2):
        under([], tree)(l, ar(B, e))
        assert count(raw(l)[2], 0) == 1
    use(g, G)
    seed = raw(ap(g, I), ns)
    assert [count(raw(g, ns)[2], i) for i in range(3)] == [1, 2, 2]
    chain = [seed] + [raw(pi("h", jtype(j), body), ns) for j in (START, OLD, NEW)]
    for i, t in enumerate(chain):
        assert tree(base, t)[0] == e
        assert len(steps(t)) == redexes(t) == int(i < 3)
        if i < 3:
            assert steps(t) == {chain[i+1]}
    x = ap(identity(e), "t")
    assert normal(raw(y, ns)) == normal(raw(x, ns))
    assert not down(raw(y, ns), raw(x, ns))
    stages = {}
    for key, j, result in [("open", OPEN, ap("p", ar(e, x), "v", e)),
                           ("one", OLD, ap(identity(ar(e, x)), "v", e)),
                           ("new", NEW, ap("v", e))]:
        ds = delta + ([("p", H)] if j == OPEN else []) + [("h", jtype(j))]
        here = under(ds, tree)
        ctx, names = context(ds)
        here(j, B)
        here(body, e)
        out = end(x, result)
        here(small, ar(e, out))
        assert tree(ctx, raw(atom, names))[0] == raw(out, names)
        for l in (L1, L2):
            head, i = first(raw(ap(l, j), names))
            assert head[1] == raw(ar(K, e), names)
            b, n = first(replace(head[2], 0, raw(call, names)))
            assert b == raw(ar(ar(e, out), e) if l == L2 else ar(e, out), names)
            stages[key] = (i, n)
    return dict(paths=stages, single_steps=len(chain)-1, exact_input=False,
                endpoint_R=True)


if __name__ == "__main__":
    assert __debug__
    print(json.dumps([run("t"), run(ap(lam("u", e, "t"), e))], sort_keys=True))
