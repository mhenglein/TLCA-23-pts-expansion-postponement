"""Fixed change and short hidden products in §18. Finite positive examples only."""
import json
from functools import cache

from arguments import extend, identity, root
from check import S, P, ap, ar, lam, one_step, pi, raw, replace
from fixed import down
from returns import H, I, bind, make_checker, redexes, under, weak_step

# The seven-argument declaration has the same syntax for all inputs.
CARRIER = ap("q", "b")
FAMILY = ap("v", "f")
DELTA = [("p", S), ("q", ar("p", S)), ("b", "p"), ("r", S),
         ("v", ar("r", ar(CARRIER, S))), ("f", "r"), ("x", CARRIER)]


def pred(x):
    return bind(pi, DELTA, ap(FAMILY, x))


NEW = pred("x")
OLD = pred(ap(identity(CARRIER), "x"))
ARG = identity(NEW)
REQUEST = ar(NEW, OLD)
AFTER = ar(NEW, NEW)
RECEIVER = pi("t", H, bind(pi, DELTA, ar(ap(FAMILY, ap("t", CARRIER, "x")), S)))


def staged(t):
    return ar(NEW, pred(ap(t, CARRIER, "x")))


@cache
def steps(t):
    """All literal one-step reducts, including in the annotations."""
    if not isinstance(t, tuple):
        return frozenset()
    k, a, b = t
    out = {(k, v, b) for v in steps(a)} | {(k, a, v) for v in steps(b)}
    if k == "app" and isinstance(a, tuple) and a[0] == "lam":
        out.add(root(t))
    return frozenset(out)


def graph(t, longest):
    """Enumerate the small acyclic graph with an independently specified bound."""
    found = set()
    ends = set()
    lengths = set()

    def visit(u, n):
        assert n <= longest
        found.add(u)
        children = steps(u)
        if not children:
            ends.add(u)
            lengths.add(n)
        for v in children:
            assert one_step(u, v)
            visit(v, n + 1)

    visit(t, 0)
    assert len(ends) == 1 and max(lengths) == longest
    return found, lengths, ends.pop()


def data(example):
    # A0 is the last generic domain. Its specialization reduces to A.
    if example == "empty":
        z, tau, a0, a, c = [], [], S, S, S
    elif example == "dependent":
        z, tau = [("j", ar(S, S))], [identity(S)]
        a0, a, c = ap("j", S), S, S
    else:
        assert example == "projection"
        p = ar(S, S)
        z, tau = [("j", ar(p, p))], [identity(p)]
        y = ar(S, ap("j", identity(S), S))
        d = bind(pi, z, y)
        a0, a = ar(d, y), ar(d, p)
        c = lam("u", d, ap("u", *tau))

    def dep(d, v):
        return pi("y", ar(d, S), ap("y", v))

    p = bind(pi, z, S)
    q = lam("g", p, ap("g", *tau))
    b = bind(lam, z, a0)
    r = bind(pi, z, ar(a0, S))
    v = lam("g", r, ap("g", *tau))

    def make(wrap):
        f = bind(lam, z + [("w", a0)], wrap(ar(S, dep(a0, "w"))))
        return [p, q, b, r, v, f, c]

    args = make(lambda x: x)
    twice = make(lambda x: ar(x, S))

    def received(t):
        return ap(v, args[5], ap(t, ap(q, b), c))

    def chosen(t):
        return ar(S, dep(a, ap(t, a, c)))

    # A separate substitution on the template gives the expected FIRST product.
    exposed = raw(ar(S, dep(a0, "w")), ("w",) + tuple(n for n, _ in reversed(z)))
    exposed = replace(exposed, 0, raw(c))
    for term in reversed(tau):
        exposed = replace(exposed, 0, raw(term))
    return args, twice, a, received, chosen, exposed


def check(example):
    args, other, a, received, chosen, exposed = data(example)
    p, q, b, r, v, f, c = args
    tree = make_checker()
    empty = under([], tree)
    for m in args + other:
        assert redexes(raw(m)) == 0
    for m, typ in ((p, S), (q, ar(p, S)), (b, p), (r, S), (f, r), (other[5], r),
                   (NEW, S), (OLD, S), (RECEIVER, S), (ARG, AFTER)):
        empty(m, typ)
    assert down(raw(ap(q, b)), raw(a))
    assert down(tree((), raw(v))[0], raw(ar(r, ar(a, S))))
    assert down(tree((), raw(c))[0], raw(a))
    assert redexes(raw(NEW)) == redexes(raw(RECEIVER)) == 0
    assert steps(raw(REQUEST)) == {raw(AFTER)}
    assert steps(raw(staged(I))) == {raw(REQUEST)}

    local = under([("t", H)], tree)
    local(staged("t"), S)
    local(chosen("t"), S)
    assert down(raw(received("t"), ("t",)), raw(chosen("t"), ("t",)))
    assert down(raw(received(I)), raw(chosen(I)))
    old = ap(v, f, ap(identity(ap(q, b)), c))
    delayed = replace(raw(chosen("t")[3], ("t",)), 0, raw(I))
    assert down(raw(old), raw(ar(S, pi("y", ar(a, S), ap("y", ap(identity(a), c))))))
    assert down(delayed, raw(pi("y", ar(a, S), ap("y", ap(identity(a), c)))))
    current = raw(ap(v, f, c))
    while current[0] == "app":
        current = weak_step(current)
        assert current is not None
    assert current == exposed
    if example != "empty":
        assert redexes(current) > 0

    def lam_arg(head):
        return lam("d", S, ap(head, *args, S))

    def product(t, h, double):
        first = ap(h, "s")
        if double:
            body = pi("z1", NEW, ap(first, *other, lam_arg(ap(h, "z1"))))
        else:
            body = pi("k", RECEIVER, ap("k", t, *args, lam_arg(first)))
        return pi("s", NEW, body)

    n = lam_arg("u")
    assert not redexes(raw(n, ("u",)))
    under([("u", OLD)], tree)(n)
    under([("u", NEW)], tree)(n)
    # Select an alternative sort for the recovered return and use a mixed rule.
    ret = chosen("t")[3]
    mixed = make_checker(other_output=raw(ret, ("d", "t")))
    under([("t", H)], mixed)(chosen("t"), S)
    env = extend(extend((), raw(H)), S)
    assert mixed(env, raw(ret, ("d", "t")))[0] == P

    counts = {}
    for double in (False, True):
        body = product("t", "h", double)
        under([("t", H), ("h", staged("t"))], tree)(body, S)
        under([("h", REQUEST)], tree)(product(I, "h", double), S)
        target = product(I, ARG, double)
        single = ap(lam("t", H, lam("h", staged("t"), ar(S, body))), I, ARG)
        pair = ap(lam("h", REQUEST, ar(S, product(I, "h", double))), ARG)
        assert redexes(raw(single)) == 1 and redexes(raw(pair)) == 2
        assert redexes(raw(target)) == (2 if double else 1)
        first = weak_step(raw(single))
        assert first is not None and raw(pair) in steps(first)
        assert root(first) == root(raw(pair)) == raw(ar(S, target))
        for name, w, cap in (("spine", single, 5), ("root", pair, 3)):
            terms, lengths, end = graph(raw(w), cap + int(double))
            assert lengths == set(range(cap + int(double) - (2 if name == "spine" else 1),
                                        cap + int(double) + 1))
            assert end[0] == "pi" and not redexes(end)
            # The concrete examples succeed at every reduct. No inference of
            # a universal result, or of absence of any other assignments.
            for u in terms:
                assert tree((), u)[0] == S
            under([("y0", w)], tree)(lam("d", S, ap("y0", S)))
            counts[name + ("_two" if double else "_one")] = sorted(lengths)
    return counts


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    print(json.dumps({s: check(s) for s in ("empty", "dependent", "projection")},
                     sort_keys=True))
