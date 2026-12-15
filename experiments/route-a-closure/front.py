"""Attack a guarded path by changing the actual implementation under an R proof."""
from collections import Counter
from functools import lru_cache
import beta
from audit import ref
from beta import inst, lift
from challenge import raw
from loops import S, app, arr, lam, pi, x, y, z
from observer import ALL, G, GUARD, END, Observer, TABLES, delayed, weak


def hide(o, u):
    return app(lam(o.c, lift(u)), o.t)


def plug(o, r, a, u):
    return pi(arr(arr(r, a), o.a), app(x, lam(lift(r), lift(u, 2))))


def lengths(o):
    @lru_cache(8192)
    def measure(t):
        return max((1 + measure(u) for u in o.moves(t)), default=0)
    return measure


def spine(t):
    rev = []
    while t[0] == '@':
        rev.append(t[2])
        t = t[1]
    return t, tuple(reversed(rev))


@lru_cache(32000)
def parallel(t, loose=False):
    """One round. The input fragment of this test has finite beta closures."""
    if len(t) == 2:
        return {t}
    op, a, b = t
    pairs = [(u, v) for u in parallel(a, loose) for v in parallel(b, loose)]
    out = {(op, u, v) for u, v in pairs}
    if op == '@' and a[0] == 'lam':
        safe = (spine(b)[0][0] != 'v' if loose else
                all(spine(r)[0][0] != 'v' for r in ref['closure'](b)))
        if safe:
            out.update(inst(u[2], v) for u, v in pairs)
    return out


def strip():
    counts = Counter()
    for n in (1, 3, 5, 7):
        for a in raw(n, 1):
            todo = list(raw(1, 1)) + [app(lam(S, y), S), app(lam(S, x), S)]
            for u in [a] + [app(lam(S, a), b) for b in todo]:
                below = ref['closure'](u)
                counts['sources'] += 1
                for v in parallel(u) - {u}:
                    assert v in below
                    residuals = ref['closure'](v)
                    for w in below:
                        assert residuals & parallel(w)
                        counts['forks'] += 1
    # A redex whose argument starts as a redex but returns x.
    a = app(lam(S, x), x)
    u = app(lam(S, arr(S, x)), a)
    v, w = arr(S, a), app(u[1], x)
    assert v in parallel(u, True) and v not in parallel(u)
    assert w in ref['closure'](u) and not parallel(w, True) & ref['closure'](v)
    return counts


def two_steps(o, r):
    # A has a three-argument redex under a product. Two parallel rounds
    # cannot turn its body into a product.
    c, t = o.c, o.t
    ctx = (o.h,)
    a = arr(c, app(lam(c, lam(c, lam(c, c))), t, t, t))
    v = arr(c, c)
    u = o.box(v)
    lhs = app(lam(arr(c, a), app(x, t)), lam(c, lift(u)))
    mid = app(lhs[2], t)
    lit = o.literal
    assert a in lit.types(ctx, lhs)
    assert mid in parallel(lhs) and u in parallel(mid)
    assert o.returned(u) == v
    after = {z for y in parallel(a) for z in parallel(y)}
    assert not after & ref['closure'](v) and v in ref['closure'](a)
    assert v in lit.types(ctx, u)
    # The same two steps now happen inside a guarded call.
    src = plug(o, r, a, lhs)
    dst = plug(o, r, a, u)
    assert dst in {z for y in parallel(src) for z in parallel(y)}
    o.exact(src)
    o.exact(dst)
    return 1


def retained(o):
    # Independent check with the actual declarations, using no box opening.
    @lru_cache(8192)
    def rank(ctx, m):
        if m[0] in ('pi', 'lam'):
            op, a, b = m
            scope = (a,) + ctx
            k = max(rank(ctx, a), rank(scope, b))
            if op == 'lam' and weak(a) in {('s', i) for i in GUARD}:
                y, args = spine(b)
                if y[0] == 'v':
                    ty = ref['shift'](scope[y[1]], y[1]+1)
                    for arg in args:
                        form = weak(ty)
                        if form[0] != 'pi':
                            return k
                        ty = ref['beta'](form[2], arg)
                    q = weak(ty)
                    if q[0] == 'pi':
                        k = max(k, 1 + rank(scope, q))
            return k
        top, args = spine(m)
        return max((rank(ctx, u) for u in args), default=0) if top[0] == 'v' else 0
    return lambda m: rank((o.h,), m)


def controls(o, r, counts):
    ctx = (o.h,)
    length = lengths(o)
    # Try to introduce the result at its unreduced assignment, here with T=C.
    # It works for a C binder but fails at r. Exhaust the finite R choices.
    e0, u = hide(o, o.c), app(x, lam(o.c, o.c))
    types = o.literal.types
    assert types(ctx, e0) and not types(ctx, arr(r, e0))
    assert types(ctx, arr(o.c, e0)) and types(ctx, arr(r, o.c))
    assert arr(o.c, e0) in types(ctx, lam(o.c, lift(u)))
    guarded = types(ctx, lam(r, lift(u)))
    assert arr(r, e0) not in guarded and arr(r, o.c) in guarded
    counts['guard_blocks_shortcut'] += 1

    # One open guard and three actuals of type C. A lambda is allowed.
    open_body = plug(o, r, o.c, x)
    assert o.literal.ep((o.c,) + ctx, open_body, o.a)
    for u in (o.t, hide(o, o.t), o.box(o.c)):
        assert o.literal.ep(ctx, u, o.c)
        p = inst(open_body, u)
        assert p == ref['beta'](open_body, u)
        o.exact(p)
        assert length(p) == int(u == o.box(o.c))
        counts['equal_type'] += 1

    # A marker can become enabled even with a delayed (non-neutral) argument.
    targets = [j for i, j in o.literal.ax if i == r[1] and j not in END]
    if not targets:
        counts['terminal_only'] += 1
        return
    s = ('s', min(targets))
    call = app(y, lam(o.c, o.c))
    m = plug(o, x, o.c, call)
    assert o.literal.ep((s,) + ctx, m, o.a)
    hidden = hide(o, r)
    assert o.literal.ep(ctx, hidden, s)
    m0, m1 = (inst(m, arg) for arg in (o.box(s), hidden))
    for t in (m0, m1):
        o.exact(t)
    assert length(m0) == 0 and length(m1) == 1
    counts['switch'] += 1


def bad_images():
    o = Observer(ALL)
    r = 's', G
    # X:a, Y:a. Both images begin with a head redex. Substituting an
    # ill-typed X turns an unrestricted domain into a guard.
    m = plug(o, y, x, app(z, lam(o.c, y)))
    assert o.literal.ep((o.a, o.a, o.h), m, o.a)
    f = lam(o.a, o.marker(r, app(x, x), h=y))
    vals = hide(o, r), app(f, f)
    assert not o.literal.ep((o.h,), vals[0], o.a)
    assert all(not o.moves(v) for v in vals)
    p = inst(inst(m, lift(vals[1])), vals[0])
    q, = o.moves(p)
    assert o.moves(q) == {q}
    return 1


def tower(o, r, k, n, stats):
    # C0 = C, C(i+1) = Ci → Ci. Double at any of these types.
    types = [o.c]
    for _ in range(k+2):
        types.append(arr(types[-1], types[-1]))

    def double(i):
        return lam(types[i+1], lam(types[i], app(y, app(y, x))))

    ctx = (o.h,)
    inc = lam(o.c, lam(o.a, app(y, o.marker(r, arr(o.c, x), h=z))))
    stop = lam(o.a, arr(o.c, x))
    assert o.batch.ep(ctx, inc, types[1]).yes
    assert o.batch.ep(ctx, stop, types[0]).yes
    it = inc if not k else double(k-1)
    for _ in range(n):
        it = app(double(k), it)
    if k:
        it = app(it, *(double(j) for j in reversed(range(k-1))), inc)
    assert o.batch.ep(ctx, it, types[1]).yes
    a = arr(o.c, app(it, o.t, o.a))
    target = app(it, stop, o.a)
    u = app(x, lam(o.c, lift(target)))
    fn = lam(a, plug(o, r, lift(a), x))
    assert o.batch.ep(ctx, fn, arr(a, o.a)).yes
    assert o.batch.infer(ctx, u).types[app(u[2], o.t)]
    assert o.batch.infer(ctx, fn).types[arr(a, o.a)]
    assert o.batch.ep(ctx, target, o.a).yes
    depth = n
    for _ in range(k+1):
        depth = 2**depth
    ans = o.a
    for _ in range(depth):
        ans = o.marker(r, arr(o.c, ans))
    expected = arr(o.c, ans)
    assert weak(target) == expected
    assert weak(a[2]) == lift(ans)
    assert weak(app(u[2], o.t)) == expected
    outer = lam(arr(o.c, a), plug(o, r, lift(a), app(x, o.t)))
    inner = lam(o.c, lift(u))
    assert o.batch.infer(ctx, outer).types[arr(arr(o.c, a), o.a)]
    assert o.batch.infer(ctx, inner).types[arr(o.c, app(u[2], o.t))]
    mid = inst(outer[2], inner)
    assert mid == plug(o, r, a, app(inner, o.t))
    b = inst(fn[2], u)
    assert ref['beta'](fn[2], u) == b
    assert retained(o)(b) == lengths(o)(b) == depth+1
    stats['tower_' + str(depth+1)] += 1


def stages(o, r, n, counts):
    # X:C, w:a. W_i a exposes M(C → W_{i+1} a).
    op = lam(o.a, o.marker(r, arr(o.c, app(y, x)), h=z))
    ty = arr(o.c, o.c)
    ctx = (o.h,)
    assert o.batch.ep(ctx, lam(o.c, op), ty).yes

    def top(i):
        return app(delayed(o, op, i), o.a)

    def base(i):
        return arr(o.c, top(i))

    def step(a):
        return arr(o.c, o.marker(r, a))

    # Check the two open contexts used to assemble V and u by substitution.
    request = app(y, lam(o.c, lift(hide(o, x))))
    assert o.batch.infer((o.a,) + ctx, request).types[app(request[2], o.t)]
    assert o.batch.ep((o.a,) + ctx, o.marker(r, arr(o.c, x), h=y), o.a).yes
    a = base(0)
    open_body = plug(o, r, lift(a), x)
    fn = lam(a, open_body)
    assert o.batch.ep(ctx, a, o.a).yes
    assert o.batch.infer(ctx, fn).types[arr(a, o.a)]
    length = lengths(o)
    keep = retained(o)
    assert length(a) == keep(a) == 0 and length(fn) == keep(fn) == 1
    for i in range(n+1):
        skeleton = delayed(o, None, i)
        assert o.batch.ep((ty,), skeleton, o.c).yes
        assert ref['beta'](skeleton, lam(o.c, op)) == delayed(o, op, i)
        assert weak(top(i)) == o.marker(r, base(i+1))
        v = base(i)
        for _ in range(i):
            v = step(v)
        u = app(x, lam(o.c, lift(hide(o, v))))
        w = app(fn, u)
        b = inst(open_body, u)
        assert ref['beta'](open_body, u) == b
        assert b == plug(o, r, a, u)
        assert o.returned(u) == v
        # Avoid enumerating assignments inside a non-normalizing V. Its
        # sort follows from the typed shift and the open step above.
        assert u == ref['beta'](request, v)
        assert length(v) == keep(v) == i and length(b) == keep(b) == i+1
        assert length(u) == keep(u) == length(w) == keep(w) == 0
        # Turn the argument into a function. Both selected redexes now
        # have lambda arguments. The second redex is created by the first.
        body = plug(o, r, lift(a), app(x, o.t))
        h = lam(arr(o.c, a), body)
        assert o.batch.infer(ctx, h).types[arr(arr(o.c, a), o.a)]
        inner = lam(o.c, lift(u))
        mid = ref['beta'](body, inner)
        assert mid == plug(o, r, a, app(inner, o.t))
        assert ref['beta'](inner[2], o.t) == u
        assert length(mid) == keep(mid) == 0
        if i:
            assert v[2][0] == 'pi' and a[2][0] == '@'
        counts['length_' + str(i+1)] += 1


if __name__ == '__main__':
    beta.MAX_NODES = 180000
    print('strip', dict(strip()), flush=True)
    stats = Counter(unguarded_images=bad_images())
    for palette in TABLES + [ALL]:
        for g in sorted(palette & GUARD):
            machine = Observer(palette)
            guard = 's', g
            controls(machine, guard, stats)
            stats['two_steps'] += two_steps(machine, guard)
            stages(machine, guard, 4 if palette == ALL else 2, stats)
            for k, n in ((0, 0), (0, 1), (0, 2), (0, 3), (1, 1)):
                tower(Observer(palette), guard, k, n, stats)
    print('guarded paths', dict(sorted(stats.items())))
