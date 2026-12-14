"""C107 under a typed recursive definition. Try the same call with its tail open."""
from collections import Counter
import json

from audit import Literal, ref
from beta import head, head_step, inst, lift, steps
from checker import Batch, check_term
from hunt import tables
from loops import S, x, y, z, app, arr, lam, loop, pi

B = pi(S, arr(arr(x, S), arr(x, S)))
R = lam(S, lam(arr(x, S), lam(y, app(y, x))))
RP = lam(S, lam(arr(x, S), lam(y, app(y, app(lam(z, x), x)))))


def decl(op):
    return pi(arr(B, S), app(x, op))


def template(k, v, d):
    # X : 0, operator z : B one level farther out. The Python names x, y, z
    # denote de Bruijn indices 0, 1, 2 throughout, regardless of binder names.
    # A contracts to X -> v. The actual has the latter type if k : v.
    a = pi(x, app(lam(d, x), v))
    actual = lam(x, k)
    # Under u:A, the last variable, test a lambda whose body has type A.
    c = pi(arr(arr(S, lift(a)), S), app(x, lam(S, z)))
    return app(y, a, lam(a, arr(S, c)), actual)


def abstract(body):
    # Exchange z:B, X:0 for X:0, z:B before abstracting z.
    def swap(i, depth):
        return 'v', 2*depth+1-i if i in (depth, depth+1) else i
    return lam(B, ref['rewrite'](body, swap))


def expose(body, op):
    # Freeze X as a variable, then compare with the full unrolling.
    plugged = inst(body, op, 1)
    assert inst(abstract(body)[2], op) == plugged
    opened = head(plugged)
    assert opened[0:2] == ('pi', S)
    tail = loop(plugged, 1)
    closed = inst(opened, tail)
    p = lam(B, loop(body))
    t = app(p, op)
    for _ in range(11):
        t = head_step(t, ref['beta'])
    assert t == closed == head(app(p, op))
    assert t == arr(S, inst(t[2], S))
    return opened, tail, closed


def controls():
    assert list(steps(RP)) == [R] and list(steps(decl(RP))) == [decl(R)]
    for op in (R, RP):
        assert B in Literal(1, 3).types((), op)
        assert head(app(lam(B, arr(S, S)), op)) == arr(S, S)
    # Opening an arbitrary replacement need not preserve the head.
    assert head(x) == x and head(inst(x, arr(S, S))) == arr(S, S)
    # Repeated exposure of X in the very same recursion never reveals a Pi.
    for body in (x, app(x, S)):
        t = loop(body)
        for stage in range(3):
            for _ in range(6 + 2*stage):
                t = head_step(t)
            expected = loop(body, stage+1)
            if body != x:
                expected = app(expected, *([S] * (stage + 1)))
            assert t == expected
    body = template(S, S, S)
    p = lam(B, loop(body))
    _, _, old = expose(body, RP)
    _, _, new = expose(body, R)
    assert old != new
    b = Batch(1, [3])
    subject = lam(S, app(y, p, S))
    for op, ty in ((RP, old), (R, new)):
        ctx = (decl(op),)
        assert b.valid(ctx) == (1, 0)
        assert b.infer(ctx, subject).types.get(ty) == 1
        assert b.ep(ctx, ty, S).yes
    # One common ancestor gives conversion despite a large comparison.
    assert app(p, R) in steps(app(p, RP))


def nested():
    # The body normalizes with z free. Supplying R exposes a second C018
    # loop in the codomain, even after abstracting the recursive tail X.
    seed = loop()
    (_, (_, (_, c, delta), h), last) = seed
    b = Batch(1, [3])
    ty, = b.infer((), c).types
    a = app(lam(S, x), ty)
    body = app(y, a, lam(a, arr(S, arr(y, app(x, delta, h, last)))), c)
    assert b.ep((S, B), body, S).yes
    assert b.ep((), lam(B, loop(body)), arr(B, S)).yes
    for op in (RP, R):
        opened, tail, closed = expose(body, op)
        assert b.ep((), tail, S).yes and b.ep((), closed, S).yes
    assert opened == arr(S, arr(x, seed))

    def normal(t):
        for i in range(101):
            u = next(ref['steps'](t), None)
            if u is None:
                return t, i
            t = u
        raise ValueError("fixture exceeded normalization budget")

    nf, count = normal(body)
    q = abstract(nf)
    assert inst(q[2], R) == inst(nf, R, 1)
    assert b.infer((S,), abstract(body)).types.get(arr(B, S)) == 1
    assert b.ep((S,), q, arr(B, S)).yes
    neutral = app(x, lift(q), S)
    assert next(steps(neutral), None) is None
    pieces, lengths = zip(*(normal(u) for u in (c, delta, h, last)))
    v = arr(x, app(*pieces))
    assert (count, lengths) == (30, (4, 1, 9, 8))
    assert b.valid((decl(R), S)) == (1, 0)
    assert b.infer((decl(R), S), neutral).types.get(lift(v)) == 1
    assert b.ep((S,), v, S).yes and b.ep((), inst(v, tail), S).yes
    print(json.dumps(dict(control='nested', body_steps=count, inner_steps=sum(lengths),
                          status='PASS')), flush=True)


def test(n, codes, body, counts):
    p = lam(B, loop(body))
    check_term(p, 0, n)
    b = Batch(n, codes, cap=32)
    source = b.infer((), p)
    mask = source.types.get(arr(B, S), 0)
    counts['templates'] += 1
    counts['input_unknown'] += (source.uncertain & ~mask).bit_count()
    if not mask:
        return
    # Check both declarations and the open body for each exact p typing.
    assert not mask & ~b.ep((S, B), body, S).yes
    assert not mask & ~b.infer((S,), abstract(body)).types.get(arr(B, S), 0)
    for op in (R, RP):
        assert not mask & ~b.infer((), op).types.get(B, 0)
        assert not mask & ~b.ep((), decl(op), S).yes
    keep = [code for i, code in enumerate(codes) if mask >> i & 1]
    b = Batch(n, keep, cap=32)
    counts['seeds'] += len(keep)
    pair = b.all
    for op in (RP, R):
        opened, tail, closed = expose(body, op)
        assert b.ep((), tail, S).yes == b.all
        assert b.ep((), app(p, op), S).yes == b.all
        # Both products have D type 0 by ordinary subject reduction.
        for ctx, product in (((S,), opened), ((), closed)):
            ans = b.ep(ctx, product, S)
            if ans.no:
                code = keep[(ans.no & -ans.no).bit_length()-1]
                print(json.dumps(dict(status='UNKNOWN', reason='replay candidate',
                                      n=n, code=code, body=body, op=op, ctx=ctx)))
                raise SystemExit(2)
            counts['unknown'] += ans.unknown.bit_count()
            counts['tested'] += len(keep)
            pair &= ans.yes
    counts['passed_both'] += pair.bit_count()


def main():
    controls()
    nested()
    for n in (1, 2, 3, 4):
        codes = (3,) if n == 1 else tuple(c for c in tables(n) if c & 1 and c >> (n*n) & 1)
        counts = Counter()
        for k in range(n):
            for v in range(n):
                for d in range(n):
                    test(n, codes, template(('s', k), ('s', v), ('s', d)), counts)
        assert counts['seeds'] and counts['tested'] == counts['seeds'] * 4
        print(json.dumps(dict(n=n, tables=len(codes), status='UNKNOWN', **counts)), flush=True)


if __name__ == '__main__':
    main()
