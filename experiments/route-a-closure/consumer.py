"""Can a consumer hide the next product until a recursive call unfolds?"""
from collections import Counter
from functools import cache
from itertools import product
import json

from audit import Literal, ref
from beta import head, lift, inst, joins
from checker import Batch, relations
from functions import spine, run_steps
from loops import S as E, app, arr, lam, loop, pi, x, y, z, w
from transition import BASE, CTX, Q, R, code, call

# Γ = g:e→e, h:ΠT:e.T. The number i is encoded by i arrows before e.
GAMMA = CTX + (arr(E, E),)
B = pi(E, arr(x, E))                   # ΠX:e.X→e
A = arr(E, arr(B, E))


def numeral(i):
    t = E
    for _ in range(i):
        t = arr(E, t)
    return t


def domain(n, g):
    return arr(app(g, n), B)


def consume(k, n, g, h):
    return app(k, app(h, app(g, n)))


def packet(f, n, g, h):
    return pi(domain(n, g), app(lift(f), lift(n),
              consume(x, lift(n), lift(g), lift(h))))


def action(b, t, h):
    return app(b, arr(R, t), lam(R, app(lift(h), lift(t))))


def opened(n, t, g, h):
    b = consume(x, lift(n), lift(g), lift(h))
    return pi(domain(n, g), action(b, lift(t), lift(h)))


# Under b:B, n:e, Y:A, h:H, g:e→e the next packet uses Y.
NEXT = packet(z, arr(E, y), ('v', 4), w)
OP = lam(E, lam(B, action(x, NEXT, w)))


def stage(i):
    return loop(OP, index=i, result=A)


def stream(i):
    return packet(stage(i), numeral(i), y, x)


def private_tags():
    # Generate open terms using X and g e as atoms. No naked g.
    # Before instantiation X is free index 0, g is free index 1.
    def protect(t, depth=0):
        if t is None:
            return ('v', depth)
        if t == R:
            return app(('v', depth+1), E)
        if len(t) == 2:
            return t
        return t[0], protect(t[1], depth), protect(t[2], depth+(t[0] != '@'))

    tag = numeral(1)
    out = arr(domain(tag, x), E)
    image = app(lam(E, lift(out)), E)
    seen = {}
    count = 0
    for size in (1, 3, 5, 7):
        for t, _ in marked(size, 0):
            m = protect(t)
            key = normal(ref['beta'](m, image))
            src = normal(m)
            assert seen.setdefault(key, src) == src
            count += 1
    # Allow g n_1 at the boundary and even an erased argument can hide
    # a collision. Replacing g itself by a constant also loses the tag.
    other = app(lam(E, lift(out, 2)), app(lam(E, x), x))
    assert normal(other) != x and normal(inst(other, image)) == normal(image)
    assert not joins(arr(domain(E, x), E), out)
    assert joins(inst(arr(domain(E, x), E), lam(E, E)), inst(out, lam(E, E)))
    return dict(terms=count, classes=len(seen))


def packet_tests():
    b = Batch(3, [code(BASE)], cap=4)
    ctx = (A,) + GAMMA
    assert b.ep(ctx, OP, A).yes
    # Take a type T and f:T→e. The open call f (h T) is neutral.
    use = lam(E, lam(arr(x, E), app(x, app(z, y))))
    assert b.ep(GAMMA, use, pi(E, arr(arr(x, E), E))).yes
    for i in range(3):
        t = stream(i)
        v = opened(numeral(i), stream(i+1), y, x)
        assert b.ep(GAMMA, stage(i), A).yes
        assert t[1] == v[1]
        assert run_steps(t[2], 8+2*i) == spine(t[2]) == v[2]
        for term in (t, v):
            assert b.ep(GAMMA, term, E).yes and b.ep(GAMMA, term, Q).yes
        j = call(v, app(x, t))
        m = app(use, t, j[1])
        assert b.ep(GAMMA, m, E).yes and run_steps(m, 2) == j
        assert b.ep(GAMMA, j, E).yes and b.ep(GAMMA, head(j), Q).yes
    # After unrolling the two presentations to a common cut, both sides
    # are p. Keep one variable for all copies of the tail.
    for n in range(1, 7):
        p = packet(x, numeral(n), z, y)
        assert b.ep(ctx, p, E).yes and b.ep(ctx, p, Q).yes
        for i in reversed(range(n)):
            p = opened(numeral(i), p, z, y)
        j = call(p, app(y, p))
        assert b.ep(ctx, j, E).yes and b.ep(ctx, head(j), Q).yes
    return dict(concrete=3, cuts=6)


def gates():
    # An extra product between successive requests. t=3 has no axiom.
    base = BASE - {(0, 0, 1)} | {(0, 0, 3), (0, 3, 1)}
    extra = [(0, 0, 1), (0, 0, 2), (0, 3, 3), (0, 3, 2), (0, 3, 0),
             (3, 0, 0), (3, 0, 1), (3, 0, 2), (3, 0, 3),
             (2, 0, 0), (2, 3, 0), (2, 2, 0)]
    bits = {r: 1 << i for i, r in enumerate(relations(4))}
    codes = []
    early = admitted = 0
    for mask in product((0, 1), repeat=len(extra)):
        facts = base | {r for r, on in zip(extra, mask) if on}
        bit = 1 << len(codes)
        codes.append(sum(bits[t] for t in facts))

        def results(left, right):
            return {c for a, b, c in (t for t in facts if len(t) == 3)
                    if a in left and b in right}

        e = {0}
        bsort = results(e, results(e, e))
        ksort = results(e, bsort)
        labels = results(ksort, e)
        if 1 in labels:
            early |= bit
        if 0 in results({2}, labels):
            admitted |= bit

    b = Batch(4, codes, cap=4)
    op = lam(E, lam(B, arr(E, action(x, NEXT, w))))
    status = b.ep((A,) + GAMMA, op, A)
    assert not status.unknown and status.yes == admitted
    assert b.ep((A,) + GAMMA, packet(x, E, z, y), Q).yes == early
    for i in range(2):
        first = loop(op, index=i, result=A)
        nxt = loop(op, index=i+1, result=A)
        assert b.ep(GAMMA, first, A).yes & admitted == admitted
        assert b.ep(GAMMA, nxt, A).yes & admitted == admitted
        t = packet(first, numeral(i), y, x)
        k = consume(x, numeral(i), z, y)
        p = packet(nxt, numeral(i+1), y, x)
        body = arr(E, action(k, lift(p), y))
        assert run_steps(t[2], 8+2*i) == spine(t[2]) == body
        assert b.ep(GAMMA, pi(t[1], body), Q).yes & admitted == admitted
    return dict(tables=len(codes), admitted=admitted.bit_count(),
                earlier=early.bit_count(), extra=(admitted & ~early).bit_count())


def eta_control():
    # W(X) : e, W(ηX) : e, with X = g and ηg = λx:e.g x.
    a = arr(E, E)
    eta = lam(E, app(z, x))
    b = Batch(3, [code(BASE)], cap=4)
    count = 0
    for i in range(3):
        w0 = lam(a, loop(app(y, x), index=i))
        u = arr(E, inst(w0[2], y))
        v = arr(E, inst(w0[2], eta))
        assert u in ref['steps'](v)
        for shift in range(5):
            b.record(lift(v, shift), lift(u, shift))
        assert b.ep(GAMMA, w0, arr(a, E)).yes
        assert b.ep(GAMMA, call(v, app(x, u)), E).yes
        assert b.ep(GAMMA, head(call(v, app(x, u))), Q).yes
    ctx = (arr(a, E),) + GAMMA
    for n in range(10):
        left = app(x, z)
        right = app(x, lift(eta))
        fixed = right
        for _ in range(n):
            left = app(z, left)
            fixed = app(z, fixed)
            right = app(lift(eta), right)
        for term, expected in ((left, False), (fixed, True)):
            l, r = arr(E, term), arr(E, right)
            assert joins(l, r) == expected
            j = call(r, app(y, l))
            for t in j, head(j):
                decision = b.ep(ctx, t, E)
                assert decision.yes if expected else decision.no
        count += 1
    return count


@cache
def normal(t):
    # Finite fixtures only. Use full compatible closure from probe.py.
    answers = [u for u in ref['closure'](t) if not list(ref['steps'](u))]
    assert len(answers) == 1
    return answers[0]


def r_sorted(ctx, t):
    return t == R or (t[0] == 'v' and ctx[t[1]] == R)


def product_at_q(ctx, t):
    return t[0] == 'pi' and not r_sorted(ctx, t[1])


@cache
def ordinary(ctx, t):
    """Infer a normalized ordinary assignment, choosing e at products."""
    if t in (E, R):
        return t
    if t[0] == 'v':
        return normal(ref['shift'](ctx[t[1]], t[1]+1))
    tag, a, b = t
    s = ordinary(ctx, a)
    if tag == '@':
        if s and s[0] == 'pi' and ordinary(ctx, b) == s[1]:
            return normal(ref['beta'](s[2], b))
        return None
    if s not in (E, R):
        return None
    ext = (a,) + ctx
    ty = ordinary(ext, b)
    if tag == 'pi':
        if ty == E and (s == E or product_at_q(ext, b)):
            return E
    elif ty and not r_sorted(ext, ty) and (s == E or product_at_q(ext, ty)):
        return pi(normal(a), ty)
    return None


@cache
def marked(size, depth):
    if size == 1:
        return ((None, True), (E, False), (R, False),
                *[(('v', i), False) for i in range(depth)])
    return tuple(((op, a, b), ma or mb)
                 for op in ('pi', 'lam', '@')
                 for left in range(1, size, 2)
                 for a, ma in marked(left, depth)
                 for b, mb in marked(size-left-1, depth+(op != '@')))


def fill(t, hole):
    if t is None:
        return hole
    if len(t) == 2:
        return t
    return t[0], fill(t[1], hole), fill(t[2], hole)


def backwards():
    stats = Counter()
    literal = Literal(3, code(BASE))
    v = arr(E, E)
    for value in (v, arr(R, v)):
        hole = app(lam(E, value), E)
        assert list(ref['steps'](hole)) == [value]
        for size in (1, 3, 5, 7):
            for template, used in marked(size, len(CTX)):
                if not used:
                    continue
                stats['raw'] += 1
                old, new = fill(template, hole), fill(template, value)
                first = ordinary(CTX, old)
                after = literal.types(CTX, new)
                if not first:
                    stats['untyped_with_typed_reduct'] += bool(after)
                    continue
                stats['ordinary'] += 1
                assert ordinary(CTX, new) == first
                before = literal.types(CTX, old)
                assert all(normal(s) == first for s in before if s != Q)
                assert after - {Q} <= before
                if Q in after and product_at_q(CTX, old):
                    assert Q in before
                stats['q_gain'] += Q in after and Q not in before
                stats['compared'] += bool(after)
    return stats


def collapse(earlier, later):
    # Only the final codomain may collapse to a literal sort.
    if earlier == later:
        return True
    if earlier[0] == 's':
        return normal(later) == earlier
    return (earlier[0] == 'pi' and later[:2] == earlier[:2]
            and collapse(earlier[2], later[2]))


def assignments():
    literal = Literal(3, code(BASE))
    t = app(lam(E, E), E)
    new = app(x, t)
    old = app(lam(E, x), new)
    stats = Counter()
    for _ in range(6):
        before = literal.types(CTX, old)
        after = literal.types(CTX, new)
        assert t not in before and t in after
        assert any(collapse(a, t) for a in before)
        assert literal.ep(CTX, old, t)
        stats['lost_exact'] += 1
        t = arr(E, t)
        old, new = lam(E, lift(old)), lam(E, lift(new))
    # Try all the same contexts, inserting h at the correct depth.
    def put(tmpl, arg, depth=0):
        if tmpl is None:
            return lift(arg, depth)
        if len(tmpl) == 2:
            return tmpl
        op, l, r = tmpl
        return op, put(l, arg, depth), put(r, arg, depth+(op != '@'))

    val = app(x, app(lam(E, E), E))
    for size in (1, 3, 5, 7):
        for tmpl, used in marked(size, len(CTX)):
            if not used:
                continue
            pre = put(tmpl, app(lam(E, x), val))
            post = put(tmpl, val)
            after = literal.types(CTX, post)
            if not after:
                continue
            stats['post'] += 1
            before = literal.types(CTX, pre)
            for target in after:
                assert any(collapse(a, target) for a in before)
                stats['types'] += 1
                stats['strict'] += target not in before
    return stats


if __name__ == '__main__':
    print(json.dumps(dict(packet=packet_tests(), tables=gates(), eta=eta_control(),
                          tags=private_tags(), fold=backwards(),
                          assignments=assignments()), sort_keys=True))
