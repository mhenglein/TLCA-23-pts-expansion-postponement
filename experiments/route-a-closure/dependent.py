"""Stress dependent calls and delayed resets. See notes/route-a-dependent.md."""
from collections import Counter
from functools import cache
import json

from beta import lift, steps
from bound import C, ID, ID_TYPE as H
from buffer import split
from checker import check_term
from data import B, FALSE, N, SUCC, TRUE, WithJoins, numeral
from dependency import CAST, D, I, Y, programs
from feedback import nf, parts, run
from hunt import tables
from loops import S as E, app, arr, lam, loop, pi, x, y, z, w
from predicate_loss import cell, check_cell, observation, under


def succ(t):
    return under(SUCC[2], t)


def make_program():
    # g,q,h,v,p,n,r,a, with a at index 0. Neither branch mentions a.
    g, q, h, v, p, n, r, a = (('v', j) for j in reversed(range(8)))
    reset = app(g, q, h, v, p, succ(n), numeral(0), observation(app(h, v)))
    retry = app(g, q, h, v, p, n, succ(r))
    body = app(q, p, n, r, C, lam(E, lift(reset)), retry, a)
    answer = E
    for domain in (E, N, N, N, H, arr(H, E), Q):
        answer, body = arr(domain, answer), lam(domain, body)
    return answer, body


def nonzero(t, yes, no):
    return app(t, B, lam(B, lift(yes)), no)


Q = arr(N, arr(N, arr(N, B)))
L, G = make_program()
# A terminating control. True if n=0 or both p>0 and r>0.
TEST = lam(N, lam(N, lam(N, nonzero(y, nonzero(z, nonzero(x, TRUE, FALSE), FALSE), TRUE))))
SEED = lam(H, app(x, C, lam(E, x), E))
FRESH = observation(app(SEED, ID))
BAD = observation(app(E, E))


@cache
def raw(i):
    return loop(G, i, result=L)


def start(p, n, r, a):
    return TEST, SEED, ID, numeral(p), numeral(n), numeral(r), a


def normal(t):
    assert next(steps(t), None) is None
    return t


def packet(k, p):
    c, delta, h, sc = parts(cell(0, L, G))
    f = lam(k, app(x, delta, h, sc, *start(p, 0, 0, E)))
    m = normal(app(x, arr(k, E), f, c))
    t = app(lam(H, m), ID)
    check_term(t, 0, 1)
    assert len(tuple(steps(t))) == 1
    assert run(t, 4) == app(cell(0, L, G), *start(p, 0, 0, E))
    return t


def walk(i, args, reset, counts):
    q, h, v, p, n, r, a = args
    new = ((succ(n), numeral(0), FRESH) if reset else (n, succ(r), a))
    actuals = q, h, v, p, *new
    end = app(raw(i+1), *actuals)
    t = app(raw(i), *args)
    for j in range(150):
        if t == end:
            counts['resets' if reset else 'retries'] += 1
            return actuals
        assert t[0] == '@' and t[2] == a
        t = run(t, 1)
        counts['head_steps'] += 1
    raise AssertionError('head budget')


def trajectories(counts):
    # Run without normalizing the counters. Reset must actually erase
    # the bad payload, even when the test does a long computation first.
    for p in range(3):
        for n0 in range(2):
            n, r = n0, 0
            args = start(p, n, r, BAD)
            for i in range(6):
                ok = n == 0 or (p > 0 and r > 0)
                assert nf(app(TEST, *args[3:6])) == (TRUE if ok else FALSE)
                args = walk(i, args, ok, counts)
                n, r = (n+1, 0) if ok else (n, r+1)
                assert tuple(map(nf, args[3:6])) == tuple(map(numeral, (p, n, r)))
                assert args[-1] == (FRESH if ok else BAD)
                # Inject the same raw failure after each reset.
                args = (*args[:-1], BAD)


# A normal dependent telescope. In its body g,X,f,u,z have indices 4..0.
DEP = pi(E, arr(arr(x, E), arr(x, C)))
CONST = lam(E, E)
PUSH = lam(E, lam(arr(x, E), lam(y, lam(E, app(
    ('v', 4), E, CONST, E, arr(x, app(z, y)))))))
ROOT = loop(PUSH, result=DEP)
NEXT = loop(PUSH, 1, result=DEP)


def contrast():
    from audit import Literal
    check = Literal(1, 3)
    t = app(lam(E, x), E)
    fn = lam(E, lam(x, E))
    assert check.ep((E,), app(fn, t, x), E)
    assert check.types((E,), x) == {E} and t != E and nf(t) == E
    # Mere untypability of a function does not survive applying it.
    invalid = lam(BAD, E)
    assert not check.types((), invalid)
    assert run(app(invalid, E), 1) == E
    assert not check.types((), BAD) and normal(BAD)


def dependent(b):
    def box(v):
        return observation(under(b, v))
    old = box(CAST)
    X0 = arr(old, D)
    # In r:old, a:old→Y use r at index 2 below u.
    ctx = arr(old, Y), old
    s = lam(arr(box(I), D), box(app(x, z)))
    call = app(ROOT, X0, s, x, E)
    before = run(call, 6+2)
    after = run(before, 1)
    stage = run(after, 1)
    assert stage == app(NEXT, E, CONST, E, arr(E, app(s, x)))
    # Stop under u,z and contract S u. Never substitute a for u in the proof.
    fn, args = split(before, 2)
    assert args == (x, E) and fn[1] == X0
    pending = fn[2][2]
    assert pending == app(NEXT, E, CONST, E, arr(x, app(lift(s, 2), y)))
    t = run(app(lift(s, 2), y), 1)
    assert t == box(app(y, ('v', 3)))
    repaired = lam(X0, lam(E, app(NEXT, E, CONST, E, arr(x, t))))
    return ctx, (call, app(repaired, *args), after, stage)


def trials(n, k, counts):
    codes = [i for i in tables(n) if n > 2 or i & 17 == 17]
    q = WithJoins(n, codes, cap=64, queries=40000)
    for p in range(3):
        answer = q.ep((), packet(k, p), E)
        assert answer.yes == q.all, (n, p, answer)
        counts['single_redex'] += len(codes)
    for name, b in programs():
        q.clear()
        assert q.ep((D,), b, E).yes == q.all
        ctx, calls = dependent(b)
        for j, t in enumerate(calls):
            d = q.ep(ctx, t, E)
            if d.yes != q.all:
                bit = (q.all & ~d.yes) & -(q.all & ~d.yes)
                raise AssertionError(('inspect', n, name, j, codes[bit.bit_length()-1],
                                      bool(d.unknown & bit)))
            counts['calls'] += len(codes)
        counts['predicates'] += len(codes)


def main():
    contrast()
    counts = Counter()
    q = WithJoins(1, [3], cap=64, queries=40000)
    for m, target, ctx in ((normal(G), L, (L,)), (normal(TEST), Q, ()),
                           (normal(SEED), arr(H, E), ()), (normal(PUSH), DEP, (DEP,)),
                           (ROOT, DEP, ()), (FRESH, E, ())):
        assert q.ep(ctx, m, target).yes
    for i in range(3):
        clean = check_cell(i, L, G)
        assert tuple(map(nf, parts(raw(i)))) == parts(clean)
        assert q.ep((), clean, L).yes and q.ep((), raw(i), L).yes
        counts['cell_pairs'] += 1
    k, = q.infer((), parts(cell(0, L, G))[0]).types
    assert q.ep((), normal(k), E).yes
    for n in (2, 3, 4):
        trials(n, k, counts)
    trajectories(counts)
    print(json.dumps(counts, sort_keys=True))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('enable assertions')
    main()
