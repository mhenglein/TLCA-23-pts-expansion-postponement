"""One-step joins, exact assignments and both historical endings. See route-a-bound.md."""
from collections import Counter, deque
from functools import lru_cache
import json

from audit import Literal, ref
from beta import head_step, lift, steps
from challenge import raw
from checker import check_term, support
from data import N, W, WithJoins, numeral
from dependency import CAST, D, I, J, Y, programs
from hunt import tables
from loops import S as E, app, arr, lam, loop, pi, x, y, z, w
from predicate_loss import observation, under

C = arr(E, E)


def erase(t):
    return app(lam(E, E), t)


def eta(f):
    return lam(E, app(lift(f), x))


def clock(n, t):
    return app(W, n, numeral(0), t)


def decl(a, stage=0):
    # Under X, F, x. The domain of k is e → X. Only its operand is new.
    f = lam(arr(E, z), app(x, lift(a, 4)))
    g = lam(E, y)
    arg = (app(f, g), app(g, lift(a, 3)), x)[stage]
    return arr(J, pi(E, pi(arr(x, E), pi(y, app(y, arg)))))


def body(b):
    old = under(b, CAST)
    target = arr(arr(E, old), E)
    # Under h, s, p, u the open spine starts with h s.
    call = app(w, z, D, lam(D, arr(E, b)), I, E)
    return pi(J, pi(target, app(x, lam(E, call))))


def gate(b, a):
    # b uses v at index 0. body(b) only sees h at index 0.
    return app(lam(decl(a), body(b)), I)


def packet(p, q, r):
    return arr(p, arr(q, erase(r)))


def family(b):
    # Under p,q,r,v,d the indices are 4,3,2,1,0.
    a = packet(clock(('v', 4), lift(b)), clock(w, x), clock(z, C))
    hidden = app(lam(D, pi(E, gate(b, a))), I)
    return pi(N, pi(N, pi(N, hidden)))


def target(b):
    return arr(E, gate(b, packet(E, E, E)))


def apply3(k, nums):
    for n in nums:
        k = under(k[2], n)
    return k


def cone(t):
    """Shortest distances on finite controls only, including annotation steps."""
    dist = {t: 0}
    todo = deque([t])
    while todo:
        v = todo.popleft()
        nxt = set(steps(v))
        assert nxt == set(ref['steps'](v))
        for u in nxt:
            if u not in dist:
                assert len(dist) < 5000
                todo.append(u)
                dist[u] = dist[v] + 1
    return dist


def small():
    counts = Counter()
    # Exact assignments and the shared reduct, in one fixed context.
    lit = Literal(1, 3)
    ctx_type = pi(N, arr(E, erase(app(x, E, lam(E, x), E))))
    goal = arr(E, erase(E))
    assert lit.sorted((), ctx_type) and lit.sorted((), goal)
    for n in range(17):
        f = app(x, numeral(n))
        d = cone(under(ctx_type[2], numeral(n)))
        assert d[goal] == n + 3 and d[C] == 1
        for t in (f, eta(f)):
            assert lit.types((ctx_type,), t) == set(d) and lit.ep((ctx_type,), t, goal)
            counts['exact'] += 1
    blocked = arr(E, erase(C))
    for t in (x, eta(x)):
        assert goal not in lit.types((blocked,), t)
        assert lit.ep((blocked,), t, goal)
        counts['expansion_only'] += 1

    b = observation(E)
    g = gate(b, x)
    out = under(body(b), I)
    assert head_step(g) == out
    # A bad operand by itself cannot obstruct the root step.
    bad = gate(b, app(E, E))
    assert not lit.types((), bad) and head_step(bad) == out
    assert E in lit.types((), out)
    shared = set(cone(g)) & set(cone(gate(b, y)))
    assert shared == set(cone(out)) | set(cone(app(lam(Y, body(b)), I)))
    assert all(not support(t) for t in shared)
    counts['common'] = len(shared)

    # Check every stopping point at both stages before the payload vanishes.
    payloads = sum((raw(n, 1) for n in (1, 3, 5)), ())
    domains = {decl(a): a for a in payloads}
    assert len(domains) == len(payloads)
    for a in payloads:
        d = cone(a)
        stages = {decl(u, i) for u in d for i in (0, 1)}
        assert set(cone(decl(a))) == stages | {Y}
        assert {domains[u] for u in stages if u in domains} == set(d) & set(payloads)
        for i in (0, 1):
            assert (E in lit.types((E,), decl(a, i))) == (E in lit.types((E,), a))
        counts['payloads'] += 1
        counts['domain_states'] += len(stages) + 1
    return counts


def recursive(n):
    # Under g : D → e and v : D. The result of the call contains g v.
    for j in range(n):
        r = ('s', j)
        tail = app(y, x)
        for form in (tail, arr(r, tail), arr(tail, r), arr(tail, tail)):
            # The predicate is under g and its own binder, independently of v.
            f = lam(D, arr(E, form))
            old = under(form, CAST)
            want = arr(arr(r, lift(old, 2)), E)  # g,v,s
            call = app(w, z, D, lift(f, 4), I, E)  # g,v,s,p,u
            b = pi(J, pi(want, app(x, lam(r, call))))
            op = lam(D, b)
            supply = loop(op, result=arr(D, E))
            yield under(op, supply)[2]


@lru_cache(64)
def prefix(v):
    for _ in range(80):
        if v == E:
            break
        nxt = head_step(v)
        assert nxt is not None and nxt == head_step(v, ref['beta'])
        v = nxt
    return v


def clocks():
    counts = Counter()
    nums = numeral(0), numeral(1)
    batch = WithJoins(2, [i for i in tables(2) if i & 17 == 17],
                      cap=4, queries=40000)
    for name, t in programs():
        b = observation(t)
        k, goal = family(b), target(b)
        assert not support(k) and not support(goal)
        assert batch.ep((), k, E).yes == batch.ep((), goal, E).yes == batch.all
        for j in range(4):
            ns = (nums[1],)*j + (nums[0],)*(3-j)
            f = app(x, *ns)
            h = apply3(k, ns)
            inputs = (clock(ns[0], under(b, I)), clock(ns[1], x), clock(ns[2], C))
            u = pi(E, gate(b, packet(*inputs)))
            assert head_step(h) == head_step(h, ref['beta']) == u
            assert head_step(u[2]) == head_step(goal[2]) == under(body(b), I)
            for term, ty in ((f, h), (eta(f), u)):
                assert not list(steps(term))
                assert batch.infer((k,), term).types.get(ty) == batch.all
                assert batch.ep((k,), term, goal).yes == batch.all
                counts['endings'] += 1

            # Try to reach the exact target by reducing the three clocks.
            # A finite prefix without success is inconclusive.
            vals = tuple(map(prefix, inputs))
            for n, v in zip(ns, vals):
                assert (v == E) == (n == nums[1])
            if not j:
                assert support(vals[1]) == 1
            if j == 3:
                assert pi(E, gate(b, packet(*vals))) == goal
                counts['exact_replays'] += 1
            else:
                counts['prefixes'] += 1
        counts[name] += 1
        batch.clear()
    return counts


def search(n):
    codes = [i for i in tables(n) if n > 2 or i & 17 == 17]
    counts = Counter()
    batch = WithJoins(n, codes, cap=16, queries=40000)
    for t in recursive(n):
        check_term(t, 1, n)
        source = batch.ep((D,), t, E)
        keep = source.yes
        counts['trials'] += len(codes)
        counts['premises'] += keep.bit_count()
        counts['unknown'] += source.unknown.bit_count()
        b = observation(t)
        assert (batch.ep((E,), gate(b, x), E).yes & keep) == keep
        for ctx, term in (((), under(body(b), I)), ((Y,), body(b))):
            r = batch.ep(ctx, term, E)
            if keep & ~r.yes:
                missing = keep & ~r.yes
                bit = missing & -missing
                raise AssertionError(('review candidate', n, codes[bit.bit_length()-1],
                                      bool(bit & r.unknown), counts['trials']))
            counts['ends'] += (keep & r.yes).bit_count()
        batch.clear()
    return counts


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    print(json.dumps(dict(finite=small(), loops=clocks(),
                          tables={n: search(n) for n in (2, 3, 4)}), sort_keys=True))
