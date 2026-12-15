"""Route A. Try to force infinite sorting descent through higher-order calls."""
from collections import Counter
from itertools import product
import json

from audit import Literal, ref
from beta import head, head_step, inst, joins, lift
from checker import Batch, support
from loops import S as E, app, arr, lam, loop, pi, x, y, z, w
from transition import BASE, CTX, Q, R, code, demand, next_pair, call

BIT = arr(E, arr(E, E))


# C = ΠK:e. Πf:K→e. (Πk:K.f k) → e
def handler(body, ctor=lam):
    return ctor(E, ctor(arr(x, E), ctor(pi(y, app(y, x)), body)))


C = handler(E, pi)
V = pi(z, app(z, x))       # in the body of a handler, under w,f,K
FINISH = handler(call(V, x))
A = pi(E, arr(arr(x, x), arr(arr(x, BIT), arr(x, arr(C, E)))))
GAMMA = CTX + (E, E)       # tag:e, t:e, h:ΠT:e.T
CLOCK = app(lam(E, z), z)  # (λ_:e.t) tag
BATCH = [code(BASE)]


def push(c, h):
    k = arr(arr(R, V), E)
    f = lam(k, app(x, lam(R, z)))
    return handler(app(lift(c, 3), k, f, app(lift(h, 3), call(V, x))))


def layer(g, h, clock, mode):
    # Under X, f, b, s, c, the newest variable is c.
    def branch(state, c):
        return app(lift(g, 5), ('v', 4), w, z, state, c)
    wait = branch(app(w, y), push(x, lift(h, 5)))
    if mode not in ('stop', 'forever', 'cast'):
        raise ValueError(mode)
    tail = branch(y, x)
    if mode == 'forever':
        end = call(tail, app(lift(h, 5), tail))
    else:
        u = app(lam(E, arr(E, x)), lift(clock, 5))
        if mode == 'cast':
            u = tail
        end = app(x, E, lam(E, lift(clock, 6)), app(lift(h, 5), u))
    body = app(z, y, end, wait)
    return lam(E, lam(arr(x, x), lam(arr(y, BIT), lam(z, lam(C, body)))))


def supply(i, mode='stop'):
    body = lam(E, layer(app(y, x), z, x, mode))
    return app(loop(body, index=i, result=arr(E, A)), CLOCK)


def machine(edges, stops):
    # Church selectors at e. No recursion or branching in the state encoding.
    width = len(edges)

    def bind(a, n, b, ctor=lam):
        for _ in range(n):
            b = ctor(a, b)
        return b

    ty = bind(E, width, E, arr)

    def state(i):
        return bind(E, width, ('v', width-1-i))

    change = lam(ty, bind(E, width, app(('v', width),
                 *(('v', width-1-i) for i in edges))))
    test = lam(ty, bind(E, 2, app(z, *(y if s else x for s in stops))))
    return ty, change, test, state(0), FINISH


def run_steps(t, count):
    for _ in range(count):
        u = head_step(t)
        assert u is not None and u == head_step(t, ref['beta'])
        t = u
    return t


def distance(edges, stops):
    seen = set()
    state = 0
    while state not in seen:
        if stops[state]:
            return len(seen)
        seen.add(state)
        state = edges[state]
    return None


def spine(t, beta=ref['beta']):
    # Independent left-spine evaluator, including the larger invalid terms.
    args = []
    for _ in range(128):
        while t[0] == '@':
            args.append(t[2])
            t = t[1]
        if not args or t[0] != 'lam':
            return app(t, *reversed(args))
        t = beta(t[2], args.pop())
    raise AssertionError('independent replay exceeded its bound')


def raw_path(t, length):
    for i in range(length):
        p = spine(t)
        assert p == spine(t, inst) and p[0] == 'pi'
        t = p[2][2][2][2]
        assert p[2] == app(x, lam(R, app(('v', 2*i+2), t)))
    return t


def chain(b, ctx, p, h, length):
    for _ in range(length):
        assert b.ep(ctx, p, E).yes and b.ep(ctx, p, Q).yes
        tail = demand(p, h)
        assert tail is not None
        # In this program the next term does not use k or d. Check before
        # dropping them to reuse the context at the next first product.
        stripped = inst(inst(tail, E), E)
        assert lift(stripped, 2) == tail
        p = head(stripped)
    assert demand(p, h) is None
    assert b.ep(ctx, p, Q).yes


def run():
    stats = Counter()
    b = Batch(3, BATCH, cap=3, queries=50000)
    ctx = (A,) + GAMMA
    for n in range(1, 4):
        for edges in product(range(n), repeat=n):
            for stops in product((False, True), repeat=n):
                delay = distance(edges, stops)
                count = n if delay is None else delay + 1
                args = machine(edges, stops)
                t = x
                for i in range(count):
                    assert head(app(t, *args))[0] == '@'
                    t = layer(t, y, lift(CLOCK), 'stop')
                m = app(t, *args)
                assert b.ep(ctx, m, E).yes
                p = head(m)
                assert p == spine(m)
                if delay is None:
                    assert p[0] == '@'
                    stats['cycle'] += 1
                    continue
                chain(b, ctx, p, 1, count)
                stats['exit_' + str(delay)] += 1
    return stats


def compare():
    # Both references must share the same stage of the computation.
    args = machine((0,), (True,))
    b = Batch(3, BATCH, cap=3)
    ctx = (A,) + GAMMA

    def check(env, h, left, right):
        u = arr(E, app(left, *args))
        v = arr(E, app(right, *args))
        l, _, p = next_pair(lift(u), lift(v))
        return joins(u, v), b.ep(env, inst(l, h), E), b.ep(env, inst(p, h), E)

    expanded = layer(x, y, lift(CLOCK), 'stop')
    for env, h, left, right, expect in (
            ((A,) + ctx, z, y, lift(expanded), False),
            (ctx, y, x, expanded, False),
            (ctx, y, expanded, expanded, True),
            (GAMMA, x, supply(0), layer(supply(1), x, CLOCK, 'stop'), True)):
        join, pre, post = check(env, h, left, right)
        assert join == expect
        assert (pre.yes and post.yes) if expect else (pre.no and post.no)
    return 4


def develop(t):
    if len(t) == 2:
        return t
    op, a, b = t
    if op == '@' and a[0] == 'lam':
        return inst(develop(a[2]), develop(b))
    return op, develop(a), develop(b)


def concrete():
    b = Batch(3, BATCH, cap=3)
    loose = Batch(3, [code(BASE | {(2, 0, 0)})], cap=3)
    stats = Counter()
    for mode in ('stop', 'cast', 'forever'):
        g = layer(x, y, lift(CLOCK), mode)
        operator = b.ep((A,) + GAMMA, g, A)
        assert operator.yes if mode == 'stop' else operator.no
        for i in range(3):
            src = supply(i, mode)
            dst = layer(supply(i+1, mode), x, CLOCK, mode)
            assert run_steps(src, 7+2*i) == dst
            assert support(develop(src)) == 2 and support(dst) == 3
            assert b.ep(GAMMA, src, A) == operator
            args = machine((*range(1, i+1), 0), (False,)*i + (True,))
            m = app(supply(0, mode), *args)
            assert b.ep(GAMMA, m, E) == operator
            p = spine(m)
            if mode == 'stop':
                assert p == head(m)
                chain(b, GAMMA, p, 0, i+1)
            else:
                raw_path(m, 4)
                if mode == 'forever':
                    # Permitting (r,e,e) admits this raw infinite path, but
                    # also permits the abstraction without q at the next call.
                    assert loose.ep(GAMMA, m, E).yes
                    assert loose.ep(GAMMA, p, E).yes and loose.ep(GAMMA, p, Q).yes
            stats[mode] += 1
    return stats


def changed():
    v = arr(E, E)
    a = arr(R, v)
    f = lam(R, app(y, v))
    redex = app(lam(a, x), f)
    k = arr(a, E)
    p = pi(k, app(x, lift(redex)))
    p1 = pi(k, app(x, lift(f)))
    literal = Literal(3, code(BASE))
    assert p1 in ref['steps'](p) and demand(p) is None and demand(p1) == v
    assert literal.ep(CTX, p, E) and literal.ep(CTX, p1, E)
    return 1


def non_normal():
    # Keep a loop as the codomain at the bottom of the visible chain.
    b = Batch(3, BATCH, cap=3)
    t = loop(arr(E, x))
    assert b.ep((), t, E).yes
    assert head(t) == arr(E, loop(arr(E, x), index=1))
    for n in range(1, 4):
        args = machine((*range(1, n), 0), (False,)*(n-1) + (True,))
        m = app(supply(0), *args)
        p = inst(head(m), t, 1)
        actual = inst(m, t, 1)
        assert p == spine(actual) and b.ep(CTX + (E,), actual, E).yes
        assert b.ep(CTX + (E,), p, Q).yes and b.ep(CTX + (E,), p, E).yes
        p = raw_path(p, n)
        assert head(p) == arr(E, app(lam(E, t), ('v', 2*n+1)))
    return 3


def neutral():
    # A reviewer suggested Z=c (h V) might need another unexpanded c.
    v = arr(E, E)
    ty = arr(v, E)
    arg = app(x, v)
    value = app(lam(ty, x), call(v, arg)[1])
    inner = app(x, lift(arg))
    outer = lam(R, app(z, lift(inner)))
    t = Literal(3, code(BASE))
    assert t.ep(CTX, value, ty) and head_step(value) is not None
    assert t.ep((ty,) + CTX, inner, E) and head(inner) == inner
    assert demand(inst(inner, value)) == v
    # It does expose a new product, but cannot type the previous demand.
    assert not t.types((ty,) + CTX, outer)
    assert t.types(CTX, inst(outer, value))
    return 1


def separated():
    # The two index families are Wᵢ D and Wᵢ e. The parameter D reduces to e.
    a = arr(E, E)
    d = app(lam(E, E), E)
    g = lam(E, arr(E, app(y, x)))
    w0 = loop(g, result=a)
    w1 = loop(g, index=1, result=a)
    b = Batch(3, BATCH, cap=10)

    def check(ctx, h, u, v, good):
        l, _, p = next_pair(lift(u), lift(v))
        assert b.agree(u, v) == good
        for t in l, p:
            decision = b.ep(ctx, inst(t, h), E)
            assert decision.yes if good else decision.no

    u, v = app(w0, d), arr(E, app(w1, E))
    assert run_steps(u, 7) == arr(E, app(w1, d))
    # Reducing both heads blindly need never reach the argument D.
    assert head_step(d) == head_step(d, ref['beta']) == E
    cur = app(w0, E)
    b.record(u, cur)
    for _ in range(7):
        nxt = run_steps(cur, 1)
        b.record(cur, nxt)
        cur = nxt
    assert cur == v
    check(CTX, x, u, v, True)
    check((a,) + CTX, y, arr(E, app(x, d)), arr(E, app(x, E)), True)
    for m, n in product(range(6), repeat=2):
        left, right = x, arr(E, y)
        for _ in range(m):
            left = arr(E, left)
        for _ in range(n):
            right = arr(E, right)
        check((E, E) + CTX, z, left, right, False)
    return 36


if __name__ == '__main__':
    print(json.dumps(dict(machines=run(), synchronization=compare(),
                          raw=concrete(), changed=changed(),
                          non_normal=non_normal(), neutral=neutral(),
                          separate_pairs=separated()), sort_keys=True))
