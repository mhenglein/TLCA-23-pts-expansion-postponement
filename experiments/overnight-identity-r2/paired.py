"""Draft #137, §§113–116. Paired data for the one-sort identity test.

Positive derivations and exact de Bruijn comparisons with shared subtrees.
No inference of non-derivability or generalization from the finite run.
See the note for the proof covering every assignment and every reduct.
"""
from functools import cache
import hashlib
import json

# Tuples are interned so that identical terms have identical node numbers.
nodes, ids, loose, free = [], {}, [], []
fresh = 0


def node(k, a=0, b=0):
    key = k, a, b
    if key in ids:
        return ids[key]
    index = len(nodes)
    if index >= 120000:
        raise RuntimeError("node bound, inconclusive")
    ids[key] = index
    nodes.append(key)
    if k in ("pi", "lam", "app"):
        loose.append(max(loose[a], loose[b] - (k != "app")))
        free.append(free[a] | free[b])
    else:
        loose.append(a+1 if k == "var" else 0)
        free.append(1 << a if k == "fresh" else 0)
    return index


e = node("sort")


def app(f, *args):
    for a in args:
        f = node("app", f, a)
    return f


@cache
def abstract(t, i, k=0):
    if not (free[t] >> i) & 1:
        return t
    op, a, b = nodes[t]
    if op == "fresh":
        assert i == a
        return node("var", k)
    return node(op, abstract(a, i, k), abstract(b, i, k + (op != "app")))


def bind(tag, a, body):
    global fresh
    i = fresh
    fresh += 1
    u = body(node("fresh", i))
    assert loose[u] == loose[a] == 0
    return node(tag, a, abstract(u, i))


def lam(a, f):
    return bind("lam", a, f)


def pi(a, f):
    return bind("pi", a, f)


def arr(a, b):
    assert loose[a] == loose[b] == 0
    return node("pi", a, b)


@cache
def lift(t, k=1, base=0):
    if not k or loose[t] <= base:
        return t
    op, a, b = nodes[t]
    if op == "var":
        return node(op, a+k)
    return node(op, lift(a, k, base), lift(b, k, base + (op != "app")))


@cache
def plug(t, x, depth=0):
    if loose[t] <= depth:
        return t
    op, a, b = nodes[t]
    if op == "var":
        return lift(x, depth) if a == depth else node(op, a-1)
    return node(op, plug(a, x, depth), plug(b, x, depth + (op != "app")))


@cache
def wh(t):
    if nodes[t][0] != "app":
        return t
    _, f, a = nodes[t]
    g = wh(f)
    if nodes[g][0] == "lam":
        return wh(plug(nodes[g][2], a))
    return app(g, a)


@cache
def joins(u, v):
    # Every positive result gives two reduction paths to a common term.
    if u == v:
        return True
    u, v = wh(u), wh(v)
    if u == v:
        return True
    k, a, b = nodes[u]
    j, c, d = nodes[v]
    return k == j and k in ("app", "lam", "pi") and joins(a, c) and joins(b, d)


@cache
def check(ctx, t):
    """R assignment. A product needs both sorts. A lambda needs its product."""
    assert not free[t] and loose[t] <= len(ctx)
    if t == e:
        return e
    if not loose[t] and ctx:
        return check((), t)
    op, a, b = nodes[t]
    if op == "var":
        return lift(ctx[-1-a], a+1)
    if op == "app":
        prod = wh(check(ctx, a))
        assert nodes[prod][0] == "pi"
        _, d, r = nodes[prod]
        assert joins(d, check(ctx, b))
        return plug(r, b)
    assert op in ("pi", "lam")
    assert wh(check(ctx, a)) == e
    v = check(ctx+(a,), b)
    if op == "pi":
        assert wh(v) == e
        return e
    p = node("pi", a, v)
    assert check(ctx, p) == e
    return p


def points(op, x, y, f):
    return op(x, lambda a: op(app(y, a), lambda b: f(a, b)))


@cache
def pred(x, y):
    return points(pi, x, y, lambda a, b: e)


@cache
def pred1(x, y, p):
    return points(pi, x, y, lambda a, b: arr(app(p, a, b), e))


def predicates(op, x, y, f):
    return op(pred(x, y), lambda p: op(pred1(x, y, p), lambda q: f(p, q)))


@cache
def D(x, y):
    return predicates(pi, x, y, lambda p, q: e)


@cache
def D1(x, y, a):
    return predicates(pi, x, y, lambda p, q: arr(app(a, p, q), e))


def algebra(op, body):
    def part(x, y):
        def finish(f):
            gtype = pi(D(x, y), lambda a: arr(D1(x, y, a), app(y, app(f, a))))
            return op(gtype, lambda g: body(x, y, f, g))
        return op(arr(D(x, y), x), finish)
    return op(e, lambda x: op(arr(x, e), lambda y: part(x, y)))


U = algebra(pi, lambda x, y, f, g: D(x, y))
V = lam(U, lambda w: algebra(pi, lambda x, y, f, g: D1(x, y, app(w, x, y, f, g))))


def move(x, y, f, g, p):
    def image(w, z):
        u = app(w, x, y, f, g)
        v = app(z, x, y, f, g)
        return app(p, app(f, u), app(g, u, v))
    return points(lam, U, V, image)


def build(t):
    def call(x, y, f, g):
        def at(p, q):
            return app(t, move(x, y, f, g, p), move(x, y, f, g, q))
        return predicates(lam, x, y, at)
    return algebra(lam, call)


tau = lam(D(U, V), build)
ups = lam(D(U, V), lambda a: lam(D1(U, V, a), build))


def sigma(x):
    return app(x, U, V, tau, ups)


def shift(x, z):
    return app(tau, sigma(x)), app(ups, sigma(x), sigma(z))


@cache
def plus(t):
    return points(lam, U, V, lambda x, z: app(t, *shift(x, z)))


@cache
def step(t):
    return predicates(lam, U, V, lambda p, q: app(t, plus(p), plus(q)))


def row(op, x, z, p, q, u, v, cont):
    def more(y, r):
        return op(app(p, u, v), lambda c:
                  op(app(q, u, v, c), lambda w: cont(y, r, c, w)))
    return op(app(sigma(x), p, q), lambda y: op(app(sigma(z), p, q, y),
                                               lambda r: more(y, r)))


def jrow(op, p, q, fn):
    def body(x, z):
        return row(op, x, z, p, q, x, z,
                   lambda y, r, c, w: fn(x, z, y, r, c, w))
    return points(op, U, V, body)


def erow(op, x, z, fn):
    def body(p, q):
        return row(op, x, z, p, q, *shift(x, z),
                   lambda y, r, c, w: fn(p, q, y, r, c, w))
    return predicates(op, U, V, body)


def J(p, q):
    return jrow(pi, p, q, lambda *_: e)


def J1(p, q, h):
    return jrow(pi, p, q, lambda *xs: app(h, *xs))


delta = points(lam, U, V, lambda x, z: erow(pi, x, z, lambda *_: e))
delta1 = points(lam, U, V, lambda x, z:
                lam(app(delta, x, z), lambda c: erow(pi, x, z, lambda *xs: app(c, *xs))))
jt = predicates(lam, U, V, J)
jt1 = predicates(lam, U, V, lambda p, q: lam(J(p, q), lambda h: J1(p, q, h)))
omega = app(tau, jt)
omega1 = app(ups, jt, jt1)

def frame(t, b):
    return pi(arr(arr(e, t), e), lambda k: app(k, lam(e, lambda _: b)))


def cbody(p, q, h, l, v, w):
    args = omega, omega1, plus(h), plus(l), v, w
    return frame(app(h, *args), app(l, *args))


def hbody(x, z, y, r, c, w):
    args = delta, delta1, y, r, step(c), step(w)
    return frame(app(c, *args), app(w, *args))


def ct(op, body_at=cbody):
    def body(p, q):
        def rest(h, l):
            return op(app(p, omega, omega1), lambda v:
                      op(app(q, omega, omega1, v), lambda w: body_at(p, q, h, l, v, w)))
        return op(J(p, q), lambda h: op(J1(p, q, h), lambda l: rest(h, l)))
    return predicates(op, U, V, body)


C, CT = ct(lam), ct(pi)
H, HT = jrow(lam, delta, delta1, hbody), jrow(pi, delta, delta1, hbody)


def make(d, l, i):
    c, h = C, H
    for _ in range(i):
        c, d, h, l = step(c), step(d), plus(h), plus(l)
    aargs = delta, delta1, h, l, step(c), step(d)
    bargs = omega, omega1, plus(h), plus(l), step(c), step(d)
    return (app(c, *aargs), app(d, *aargs)), (app(h, *bargs), app(l, *bargs))


def stages(n):
    data = []
    def ys(d):
        def run(l):
            for i in range(n+1):
                for t, b in make(d, l, i):
                    def read(u):
                        return abstract(abstract(u, nodes[l][1]), nodes[d][1], 1)
                    data.append((read(t), read(b), read(frame(t, b))))
            return e
        return lam(HT, run)
    lam(CT, ys)
    return data


@cache
def normal(t):
    v = wh(t)
    k, a, b = nodes[v]
    if k not in ("pi", "app", "lam"):
        return v
    return node(k, normal(a), normal(b))


@cache
def nfcheck(ctx, t):
    """Positive NF derivation. All binder domains in this test are normal."""
    assert not free[t] and loose[t] <= len(ctx)
    if t == e:
        return e
    if not loose[t] and ctx:
        return nfcheck((), t)
    op, a, b = nodes[t]
    if op == "var":
        return lift(ctx[-1-a], a+1)
    if op == "app":
        prod = nfcheck(ctx, a)
        assert nodes[prod][0] == "pi"
        _, d, r = nodes[prod]
        assert d == nfcheck(ctx, b)
        return normal(plug(r, b))
    assert op in ("pi", "lam")
    assert nfcheck(ctx, a) == e
    assert normal(a) == a
    v = nfcheck(ctx+(a,), b)
    if op == "pi":
        assert v == e
        return e
    p = node("pi", a, v)
    assert nfcheck(ctx, p) == e
    return p


def next_step(m):
    k, f, a = nodes[m]
    assert k == "app"
    tag, _, b = nodes[f]
    if tag == "lam":
        return plug(b, a)
    return app(next_step(f), a)


def steps(m, n):
    for _ in range(n):
        m = next_step(m)
    return m


def spine(m):
    args = []
    while nodes[m][0] == "app":
        _, m, a = nodes[m]
        args.append(a)
    return m, tuple(reversed(args))


def six(m, args):
    for a in args:
        k, _, b = nodes[m]
        assert k == "lam"
        m = plug(b, a)
    return m


@cache
def size(t):
    k, a, b = nodes[t]
    if k in ("pi", "app", "lam"):
        return 1 + size(a) + size(b)
    assert k != "fresh"
    return 1


@cache
def digest(t):
    k, a, b = nodes[t]
    if k in ("pi", "app", "lam"):
        data = k.encode() + digest(a) + digest(b)
    else:
        assert k in ("sort", "var")
        data = k.encode() + str(a).encode()
    return hashlib.sha256(data).digest()


def fixed():
    """Closed three-argument test. The binder for d precedes that for l."""
    typ = pi(e, lambda x: arr(x, x))
    ident = lam(e, lambda x: lam(x, lambda y: y))
    lt = ct(pi, lambda *_: e)
    assert check((), C) == lt

    def closure(f):
        return pi(CT, lambda d: pi(HT, lambda l:
                  app(f, delta, delta1, H, l, step(C), step(d))))
    r = normal(lam(lt, closure))
    g = lam(typ, lambda p: app(p, arr(normal(lt), e), r, normal(C)))
    start = app(g, ident)
    assert normal(g) == g and normal(ident) == ident
    assert nfcheck((), g) == arr(typ, e)
    assert nfcheck((), ident) == typ
    assert nfcheck((), start) == e
    assert check((), g) == arr(typ, e)
    assert check((), start) == e
    return g, ident, start


def run(n=2):
    ctx = CT, HT
    assert check((), CT) == check((), HT) == e
    data = stages(n)
    lengths = []
    for j, ((t, b, _), (_, _, target)) in enumerate(zip(data, data[1:])):
        i = j//2
        assert check(ctx, t) == e
        assert check(ctx, b) == target
        assert steps(t, 2*i + 6) == target
        head, args = spine(steps(b, 2*i))
        assert head == node("var", 1-j%2) and len(args) == 6
        u = CT if j % 2 == 0 else HT
        for a in args:
            assert nodes[u][0] == "pi"
            u = plug(nodes[u][2], a)
        assert u == target
        lengths.append(2*i+6)
    a0, b0, f0 = data[0]
    assert check(ctx, b0) == data[1][2] == wh(a0)
    seed = node("pi", CT, node("pi", HT, a0))
    assert check((), seed) == e
    g, ident, start = fixed()
    close = steps(start, 4)
    k, d, inside = nodes[close]
    tag, l, call = nodes[inside]
    assert k == tag == "pi" and (d, l) == (normal(CT), normal(HT))
    fun, args = spine(a0)
    assert fun == C and len(args) == 6
    args1 = tuple(map(normal, args))
    assert call == app(normal(C), *args1)
    assert six(C, args) == data[1][2]
    last = steps(call, 6)
    assert last == six(normal(C), args1)
    lost = node("pi", d, node("pi", l, last))
    assert not free[lost] and not loose[lost]
    # Controls. The final subject has a visible product and the nested
    # introduced body has the required variable head after its shifts.
    assert nodes[last][0] == "pi"
    ktag, khead, arg = nodes[nodes[last][2]]
    assert ktag == "app" and khead == node("var", 0) and nodes[arg][:2] == ("lam", e)
    bh, bs = spine(nodes[arg][2])
    assert bh == node("var", 2) and len(bs) == 6
    assert not joins(e, CT) and not joins(CT, HT)
    assert not joins(nodes[check((), g)][1], e)
    values = {name: [size(v), digest(v).hex()] for name, v in
              (("seed",seed), ("F0",f0), ("g",g), ("endpoint",lost))}
    return dict(stage_lengths=lengths, fixed_path=[4, 6], terms=values,
                shared_nodes=len(nodes))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("run without -O")
    print(json.dumps(run(), indent=2))
