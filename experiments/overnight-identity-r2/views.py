"""§45. Two finite tag tables at dependent projections of the identity test."""
from functools import cache
import json

from arguments import identity, normal
from check import S, ap, ar, check as ordinary, lam, pi, raw, replace, tower
from returns import A, D, D0, bind, machine, make_checker, redexes, under, weak_step
from signed import Bounds


class Policies(Bounds):
    def __init__(self, size):
        super().__init__()
        self.tags = range(size)
        self.names = {}

    def parts(self, i):
        # The second component indexes all the codomain choices by tag.
        return self.arrow[i]

    @cache
    def tag(self, t, env):
        if isinstance(t, int):
            return env[t]
        if t == S or t[0] == "app":
            return 0
        if t[0] == "lam":
            return self.tag(t[2], (self.tags[-1],) + env)
        assert t[0] == "pi"
        return (1 + self.tag(t[1], env)) % len(self.tags)

    def slot(self, key, pair=None):
        if key not in self.names:
            self.names[key] = self.new(pair)
        return self.names[key]

    @cache
    def proj(self, t, env):
        if t == S:
            return self.slot(S)
        assert isinstance(t, tuple)
        k, a, b = t
        if k == "app":
            return self.slot(("app", self.tag(a, env), self.tag(b, env)))
        assert k == "pi"  # No bare bound variable is needed at a leaf.
        pair = self.proj(a, env), tuple(self.proj(b, (v,) + env) for v in self.tags)
        return self.slot(("pi", pair), pair)

    def compare(self, cases):
        for x, y, names in cases:
            env = tuple(int(v == "v" and len(self.tags) == 2) for v in names)
            self.le(self.proj(raw(x, names), env), self.proj(raw(y, names), env))
        self.saturate()
        return (len(self.lo), self.facts, self.shortest(self.lo),
                self.shortest(self.hi))


def supply(t, ds, qs):
    ns = tuple(reversed([n for n, _ in ds]))
    result = raw(t, ns)
    for q in reversed(qs):
        result = replace(result, 0, raw(q))
    return result


def fixture(dependent):
    ds = [("u", ar(S, S))]
    qs = [identity(S)]
    cases = [(S, S, ())]

    def wrap(t):
        return pi("x", S, t) if dependent else t

    if dependent:
        c = bind(pi, ds, S)
        ds.append(("v", ar(c, S)))
        qs.append(lam("z", c, ap("z", qs[0])))
        cases.append((S, S, ("u",)))
        leaf = ap("u", "x")

        def view(t):
            return ap("v", lam("t", ar(S, S), t))

    else:
        leaf = S

        def view(t):
            return ap("u", t)

    p = ar(leaf, leaf)
    q = ar(p, leaf)
    x, y = wrap(ar(p, q)), wrap(ar(view(p), view(q)))
    names = tuple(reversed([n for n, _ in ds]))
    cases.append((x, y, names))
    check = make_checker()
    for i, (_, typ) in enumerate(ds):
        assert check((), raw(qs[i]))[0] == supply(typ, ds[:i], qs[:i])
    c = bind(pi, ds, x)
    last = lam("z", c, ap("z", *qs))
    assert under(ds, check)(x, S) == under(ds, check)(y, S) == 0
    left, right = [supply(t, ds, qs) for t in (x, y)]
    given = check((), raw(last))[0]
    assert given == ("pi", raw(c), left)
    assert normal(left) == normal(right)
    assert redexes(right) > redexes(left)
    end = pi("k", c, pi("l", ar(y, S), ap("l", ap("w", "k"))))
    ds.append(("w", ar(c, y)))
    qs.append(last)
    assert under(ds, check)(end, S) == 0
    call = raw(machine(ds, end, qs, 0))
    assert redexes(call) == 1 and check((), call)[0] == S
    assert normal(call) == normal(supply(end, ds, qs))
    one, two = (Policies(n).compare(cases) for n in (1, 2))
    assert all(one[2:]) and two[2:] == (0, 0)
    return dict(one=one, two=two, redexes=(redexes(left), redexes(right)))


def hidden():
    # The last tag is 1 in the two-tag interpretation. A is the identity at J.
    seed, w = tower("identity"), "x"
    ident = identity(S)
    def view(p):
        leaf = ap(lam("j", D0, ap(lam("t", S, w), S)), p)
        first = ar(seed, leaf)
        second = ar(first, leaf)
        return ar(first, second), ar(ap(ident, first), ap(ident, second))

    def fun(p):
        x, y = view(p)
        body = pi("k", ar(ar(x, y), S), ap("k", identity(x)))
        return lam(w, S, body)

    def ret(p, old):
        a = ap(ident, "w") if old else "w"
        return pi("w", S, ap(fun(p), a))

    assert ordinary(seed)[0] == S
    for old in (False, True):
        u = ap(lam("p", D, ret("p", old)), A)
        assert ordinary(u)[0] == S
        v = raw(ret(A, old))
        assert weak_step(raw(u)) == v and weak_step(v) is None
        assert ordinary(ret(A, old))[0] == S
    a, b = view(A)
    # Decompose a common outer product to check both tags for x in the body.
    compare = [(pi(w, S, a), pi(w, S, b), ())]
    one, two = (Policies(n).compare(compare) for n in (1, 2))
    assert all(one[2:]) and two[2:] == (0, 0)
    return dict(one=one, two=two)


if __name__ == "__main__":
    for kind in (False, True):
        print("dependent" if kind else "simple", json.dumps(fixture(kind)))
    print("opaque", json.dumps(hidden()))
