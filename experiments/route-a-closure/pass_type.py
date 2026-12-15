"""Project rigid calls through their actual argument. See notes/route-a-pass.md."""
from collections import Counter
from functools import lru_cache
from itertools import product

import beta
from audit import Literal, ref
from beta import head, head_step, inst, lift
from checker import Batch
from delivery import edges, erase
from loops import S, app, arr, lam, loop, pi, x, y, z
from retention import CTX, I, call, chain, drop, g, h, look, slot, source, v


def d(t):
    return pi(t, S)


@lru_cache(32768)
def project(t, depth=0):
    """Keep h as the identity. Ground a and d after projecting w."""
    if t[0] == 's':
        return S
    if t[0] == 'v':
        return I if t[1] == depth + 1 else t
    op, a, b = t
    if op == '@':
        return app(project(a, depth), project(b, depth))
    if op == 'lam':
        return lam(S, project(b, depth + 1))
    w = slot(b)
    if w:
        return d(d(drop(project(w, depth + 2))))
    return d(project(a, depth))


def depth(t):
    n = 0
    while t[0] == 'pi':
        n += 1
        t = t[1]
    return n, t


def common(t, u, limit=48):
    """Search for one finite common reduct, retaining every visible D.

    A layer is a prefix of head contractions, then descent under D.
    A meet before the next contraction can give a tighter bound.
    """
    a, b = project(t), d(project(u))
    for k in range(limit):
        va, vb = {a}, {b}
        for _ in range(100):
            if va & vb:
                return min(k + depth(p)[0] for p in va & vb)
            if a[0] == b[0] == 'pi':
                a, b = a[1], b[1]
                break
            aa, bb = head_step(a), head_step(b)
            if aa is None and bb is None:
                return None
            if aa is not None:
                assert aa == head_step(a, ref['beta'])
                a = aa
                va.add(a)
            if bb is not None:
                assert bb == head_step(b, ref['beta'])
                b = bb
                vb.add(b)
        else:
            return None
    return None


def child(p, depth=0):
    """Match literally, keeping earlier a and d names free."""
    if p[0] != 'pi' or p[2][0] != '@':
        return None
    f, a = p[2][1:]
    if f[:2] != ('@', lift(g, depth+1)) or a[:2] != ('lam', S):
        return None
    w = slot(p[2])
    if w and w[:2] == ('@', lift(h, depth+2)):
        return w[2]
    return None


def visible(t):
    w = child(head(t))
    return None if w is None else drop(w)


def expose(t, moves, stopped, depth=0):
    """Only head steps in the demanded positions, before projection."""
    if not moves and not stopped:
        return t
    p = head(t)
    w = child(p, depth)
    if not moves:
        assert p[0] == 'pi' and w is None
        return p
    assert w is not None
    tail = expose(w, moves-1, stopped, depth+2)
    return pi(p[1], app(p[2][1], lam(S, app(y, app(lift(h, depth+2), tail)))))


def filled(t, value, depth=0):
    # A failed product is rigid here. No unresolved lambda on the way.
    w = child(t, depth)
    if w is None:
        assert t[0] == 'pi'
        return lift(value, depth)
    return d(d(drop(app(I, filled(w, value, depth+2)))))


def check_stop(t, u, n):
    # Verify the sharp witness, using only the literal-prefix hole rule.
    stopped, other = (u, t) if n % 2 else (t, u)
    p = expose(stopped, n//2, True)
    r = expose(other, (n+1)//2, False)
    code = app(I, project(r))
    for _ in range((n+1)//2):
        code = head(code)[1][1]
    assert code[:2] == ('@', I)
    a, b = filled(p, d(code)), app(I, project(r))
    if n % 2:
        a, b = b, a
    a, b = a, d(b)
    # Use the independent substitution code on the actual witnesses.
    for _ in range(n+1):
        while a[:2] == ('@', I):
            a = ref['beta'](a[1][2], a[2])
        while b[:2] == ('@', I):
            b = ref['beta'](b[1][2], b[2])
        assert a[0] == b[0] == 'pi'
        a, b = a[1], b[1]
    assert a == b == code and a[0] != 'pi'


def trials():
    counts = Counter()
    q = Batch(1, [3], cap=10, queries=60000)
    for n in range(5):
        for word in product(('static', 'delayed', 'whole', 'head'), repeat=n):
            t, u = chain(word)
            q.clear()
            assert q.ep(CTX, source(t, u), S).yes
            k = common(t, u)
            assert k == n+1, word
            check_stop(t, u, n)
            counts['typed pairs'] += 1
            if n <= 2:
                assert Literal(1, 3).ep(CTX, source(t, u), S)
            if n <= 3:
                meets = ref['closure'](project(t)) & ref['closure'](d(project(u)))
                assert meets and min(depth(p)[0] for p in meets) == k
                counts['literal joins'] += len(meets)
            for _ in word:
                w = visible(t)
                assert w and look(t)[1] == w
                counts['visits'] += 1
                t, u = u, w
            assert visible(t) is None
    print('Finite prefixes:', dict(counts))


def substitution():
    from challenge import raw

    counts = Counter()
    values = raw(1, 2) + raw(3, 2)
    for w in raw(1, 5) + raw(3, 5):
        for body in (app(v(2), S, lam(S, app(y, w))), app(y, lam(S, w))):
            t = pi(arr(x, S), body)
            for u in values:
                assert project(ref['beta'](t, u)) == ref['beta'](project(t, 1), project(u))
                counts['slot' if slot(body) else 'other'] += 1
    print('Substitution:', dict(counts))


def controls():
    lit = Literal(1, 3)

    def frame(w):
        return app(v(2), S, lam(S, app(y, w)))

    def wrap(b):
        return lam(S, pi(arr(S, S), b))

    a = wrap(frame(z))
    b = wrap(frame(app(I, z)))
    c = wrap(app(I, frame(z)))
    for t in (a, b, c):
        assert lit.ep(CTX, t, arr(S, S))
        assert a in ref['closure'](t)
    assert project(a) in ref['closure'](project(b))
    assert not ref['closure'](project(c)) & ref['closure'](project(a))
    # The mismatch can remain after supplying a well typed argument.
    value = arr(S, S)
    for t in (a, c):
        assert lit.ep(CTX, app(t, value), S)
    assert not ref['closure'](project(app(a, value))) & ref['closure'](project(app(c, value)))
    # A hole under an unapplied parameter would certify a false bound.
    t = app(a, app(h, S))
    assert lit.ep(CTX, source(t, value), S) and visible(t) == S
    bogus = d(app(I, project(value)))
    assert depth(bogus)[0] == 1 and common(t, value) == 2
    assert bogus in ref['closure'](app(lam(S, lift(bogus)), app(I, S)))
    # A real visit followed by a nonmatching product. No basic join.
    r = pi(arr(S, S), app(lift(g), S, lam(S, app(y, value))))
    assert lit.ep(CTX, source(r, r[1]), S)
    assert not ref['closure'](project(r)) & ref['closure'](d(project(r[1])))
    t = pi(r, app(lift(g), lift(inst(r[2], app(h, value))),
                  lam(S, app(y, app(lift(h, 2), value)))))
    assert lit.ep(CTX, source(t, r), S)
    assert visible(t) == value and visible(r) is None
    assert not ref['closure'](project(t)) & ref['closure'](d(project(r)))
    check_stop(t, r, 1)
    # Projected h can expose products after the real scan has stopped.
    raw = app(h, arr(S, S))
    assert visible(raw) is None and head(project(raw)) == d(S)
    assert depth(app(I, d(S)))[0] == 0 and head(app(I, d(S))) == d(S)
    print('Controls: two identities, unsound early hole, missing basic join')


# L = Pi X:S. (X -> S) -> S. F pushes one more product.
L = pi(S, arr(arr(x, S), S))
end = lam(S, lam(arr(x, S), y))


def advance():
    # k, X, B (newest first B) followed by z and d in the callback.
    dom = pi(y, app(y, x))
    arg = app(v(4), y)
    body = app(v(4), app(y, lift(arg)),
               lam(S, app(y, lift(arg, 2))))
    return lam(L, lam(S, lam(arr(x, S), app(z, dom, lam(dom, body)))))


F = advance()


def compact(i, base):
    term = end
    for _ in range(i):
        term = app(x, term)
    return app(lam(arr(L, L), app(term, lift(base), lam(lift(base), S))), F)


def build(n, base):
    # X[i+1] = Pi v:X[i].B[i](v), B[i] sees one extra binder.
    xs, bs, ts = [base], [S], [base, arr(base, S)]
    for i in range(n):
        c, b = xs[i], bs[i]
        xs.append(pi(c, b))
        actual = app(h, c)
        bs.append(app(lift(g), lift(inst(b, actual)), lam(S, app(y, lift(actual, 2)))))
        decl = pi(compact(i-1, base), bs[i-1]) if i else base
        dom = pi(decl, b)
        block = pi(lift(dom), app(lift(g, 2), lift(b), lam(S, app(y, z))))
        ts.append(app(lam(decl, block), app(h, ts[i])))
    return xs, bs, ts


def stress(n, base):
    q = Batch(1, [3], cap=20, queries=60000)
    _, bs, ts = build(n, base)
    counts = Counter()
    for i in range(1, n+2):
        t, u = ts[i], ts[i-1]
        q.clear()
        target = arr(S, inst(bs[i-1], app(h, u)))
        assert q.ep(CTX, lam(S, lift(call(t, u))), target).yes
        counts['typed'] += 1
        counts['max queries'] = max(counts['max queries'], len(q.memo))
        assert common(t, u) == i
        check_stop(t, u, i-1)
        for j in range(i, 1, -1):
            assert visible(t) == ts[j-2]
            t, u = u, ts[j-2]
            counts['visits'] += 1
        assert visible(t) is None
        if i >= 5:
            # After the old edit the left comparison starts at D(K).
            p, w = look(ts[i])
            k = erase(p[1][1])
            assert w == ts[i-2] and k == erase(compact(i-3, base))
            assert not list(ref['steps'](erase(F)))
            assert next(edges(k))[1:] == (i-4, i-4)
            assert head(k)[0] == 'pi'
            counts['forced comparisons'] += 1
        for term, length in [(project(ts[i]), i), (project(ts[i-1]), i-1)]:
            for _ in range(length):
                term = head(term)[1]
            while term[:2] == ('@', I):
                term = term[2]
            assert term == project(base)
    return dict(counts)


def tables():
    q = Batch(2, range(4096), cap=8, queries=20000)
    seed = q.mask[0, 0] & q.mask[0, 0, 0]
    _, bs, ts = build(4, S)
    results = []
    for i in (1, 2, 5):
        t, u = ts[i], ts[i-1]
        goal = CTX, lam(S, lift(call(t, u))), arr(S, inst(bs[i-1], app(h, u)))
        ans = q.ep(*goal)
        assert not ans.unknown and not (seed & ~ans.yes)
        if i < 5:
            for j in range(4096):
                lit = Literal(2, j)
                assert lit.ep(*goal) == bool(ans.yes >> j & 1)
                lit.types.cache_clear()
        else:
            # F's first k argument forces 000, and h T0 forces 0:0.
            assert ans.yes == seed
        results.append(ans.yes.bit_count())
    print('Two-sort positives at lengths 0, 1, 4:', results)


def infinite_tail():
    for i in range(8):
        a, b = (loop(arr(x, S), index=j) for j in (i, i+1))
        assert head(a) == arr(b, S)
        assert head(project(a)) == d(project(b))
    print('Infinite product tail:', stress(5, loop(arr(x, S))))


if __name__ == '__main__':
    beta.MAX_NODES = 500000
    controls()
    substitution()
    trials()
    tables()
    assert Literal(1, 3).ep(CTX, F, arr(L, L))
    print('Duplicating function:', stress(8, S))
    infinite_tail()
