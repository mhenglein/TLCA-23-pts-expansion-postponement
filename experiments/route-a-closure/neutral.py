"""Search for an infinite typing demand after deleting neutral identity calls."""
from collections import Counter
from itertools import product

import beta
from audit import Literal, ref
from beta import inst, lift, Limit
from challenge import raw
from checker import Batch, check_term, relations
from front import spine, retained, plug, hide
from loops import app, arr, lam, pi, x, y, z
from observer import ALL, B, E, G, GUARD, P, Q, RESTRICT, TABLES, Observer, weak, delayed


def wrap(o, w, b):
    return app(lam(w, lam(o.c, y)), b, o.t)


def project(o, t):
    """Select the payload. Never use the result as the body of an outer guard."""
    if t[0] != '@' or t[2] != o.t:
        return None
    f = t[1]
    if f[0] == '@' and f[1][0] == 'lam' and f[1][2] == lam(o.c, y):
        return f[2]
    if f[0] == 'lam' and f[1] == o.c:
        u = inst(f[2], o.t)
        if lift(u) == f[2]:     # the argument must be unused
            return u


def erase(m):
    """One simultaneous erasure. Do not iterate on newly made redexes."""
    if len(m) == 2:
        return m, 0
    op, a, b = m
    domain, i = erase(a)
    if (op == 'lam' and b[0] == '@' and b[1][0] == 'lam'
            and b[1][1][0] == 'pi' and b[1][2] == x and spine(b[2])[0][0] == 'v'):
        value, j = erase(b[2])
        assert ref['beta'](b[1][2], value) == value
        return lam(domain, value), i + j + 1
    rhs, j = erase(b)
    return (op, domain, rhs), i + j


def moves(o, ctx, m, variables=True):
    todo = [(ctx, m)]
    seen, out = set(), set()
    while todo:
        scope, t = todo.pop()
        if (scope, t) in seen:
            continue
        seen.add((scope, t))
        if t[0] not in ('lam', 'pi'):
            h, args = spine(t)
            if h[0] == 'v':
                todo.extend((scope, a) for a in args)
            u = project(o, t)
            if u is not None:
                todo.append((scope, u))
            continue
        op, a, b = t
        ext = (a,) + scope
        todo.extend(((scope, a), (ext, b)))
        if op != 'lam' or spine(b)[0][0] != 'v':
            continue
        ann = weak(a)
        if ann not in {('s', g) for g in GUARD}:
            if not variables or ann[0] != 'v':
                continue
            if weak(scope[ann[1]]) not in {('s', j) for j in RESTRICT}:
                continue
        h, args = spine(b)
        ty = lift(ext[h[1]], h[1] + 1)
        for u in args:
            q = weak(ty)
            if q[0] != 'pi':
                break
            ty = inst(q[2], u)
            assert ty == ref['beta'](q[2], u)
        else:
            q = weak(ty)
            if q[0] == 'pi':
                out.add((ext, q))
    return out


def search(o, root, depth=10, ctx=None, variables=True):
    """Revisiting an entire earlier state up to weakening guarantees a raw path."""
    def walk(scope, t, past):
        for prev, p in past:
            extra = len(scope) - len(prev)
            if extra >= 0 and scope[extra:] == prev and t == lift(p, extra):
                return 'repeat'
        if len(past) > depth:
            raise Limit('path')
        ans = 0
        for ext, q in moves(o, scope, t, variables):
            k = walk(ext, q, past + [(scope, t)])
            if k == 'repeat':
                return k
            ans = max(ans, 1+k)
        return ans
    ctx = (o.h,) if ctx is None else ctx
    check_term(root, len(ctx), 6)
    return walk(ctx, root, [])


def project_trials(stats):
    o = Observer(ALL)
    # Payload can have reductions even if the unused argument is normal.
    for n in (1, 3, 5, 7):
        for u in raw(n, 1):
            a = app(lam(o.a, x), o.c)
            start = wrap(o, a, u)
            cone = ref['closure'](u)
            for v in ref['closure'](start):
                # A projection can be gone, half reduced, or still written.
                assert v in cone or project(o, v) in cone
                stats['projection_reducts'] += 1
            stats['projections'] += 1


def shortcut(o, palette, stats):
    for p in palette & {P, B}:
        # W:p, z:W. W is neither a product nor a sort.
        ctx = (('s', p), o.h)
        types = o.literal.types
        assert not types(ctx, lam(x, x))
        assert types(ctx, lam(x, lam(o.c, y)))
        term = wrap(o, y, x)
        assert types((x,) + ctx, term) == {y}
        assert x in ref['closure'](term)
        stats['no_identity'] += 1


def mark(o, r, w, u):
    """P(w,u) with an identity at w just inside the guarded lambda."""
    assert w[0] == 'pi' and spine(u)[0][0] == 'v'
    return plug(o, r, w, app(lam(w, x), u))


def poly(o, r, stats):
    # h:D, D = ΠA:a.A → C → A. The extra C covers restricted a.
    d = pi(o.a, arr(x, arr(o.c, x)))
    w = pi(o.a, arr(x, arr(o.c, hide(o, x))))
    ctx = (d, o.h)
    assert d in ref['closure'](w) and w not in ref['closure'](d)
    assert o.literal.ep((o.h,), d, o.a)
    u = x
    for _ in range(5):
        b = mark(o, r, w, u)
        target, count = erase(b)
        assert count == 1 and target == plug(o, r, w, u)
        assert o.literal.types(ctx, u) == {d}
        assert o.literal.ep(ctx, b, o.a) and o.literal.ep(ctx, target, o.a)
        assert o.batch.ep(ctx, b, o.a).yes and o.batch.ep(ctx, target, o.a).yes
        assert search(o, b, ctx=ctx) == 0 and search(o, target, ctx=ctx) == 1
        assert {q for _, q in moves(o, ctx, target)} == {d}
        stats['poly'] += 1
        u = app(u, d, u, o.t)


def barriers(o, r, stats):
    witness = o.box(o.c)
    m = plug(o, r, o.c, witness)
    wrong = plug(o, r, o.c, wrap(o, o.c, witness))
    nested = wrap(o, o.a, m)
    assert retained(o)(nested) == 0
    for p, want in [(m, 1), (wrong, 0), (nested, 1)]:
        o.exact(p)
        assert search(o, p) == want
        for q in ref['closure'](p):
            assert search(o, q) >= want
            stats['finite_checks'] += 1
    assert m in ref['closure'](wrong)


    # The parent can erase its whole argument. A projection also erases W.
    kill = app(lam(o.a, o.a), m)
    assert o.literal.ep((o.h,), kill, o.a) and o.a in ref['steps'](kill)
    assert search(o, kill) == 0
    opaque = wrap(o, lift(m), x)
    assert o.literal.ep((m, o.h), opaque, lift(m))
    assert x in ref['closure'](opaque)
    assert search(o, opaque, ctx=(m, o.h)) == 0
    stats['erasing'] += 1

    # The ordinary no-move example becomes a move after instantiation.
    choices = {b for a, b in o.literal.ax if a == r[1]
               and any(i == b for i, _ in o.literal.ax)}
    if not choices:
        stats['terminal_only'] += 1
        return
    s = ('s', min(choices))
    scope = (s, o.h)
    body = plug(o, x, o.c, lift(witness))
    assert o.literal.ep(scope, body, o.a)
    assert search(o, body, ctx=scope, variables=False) == 0
    assert search(o, body, ctx=scope) == 1
    arg = hide(o, r)
    assert o.literal.ep((o.h,), arg, s)
    instanced = inst(body, arg)
    o.exact(instanced)
    assert search(o, instanced) == 1
    stats['hidden_guard'] += 1


def mismatch(o, r, stats):
    # Even a neutral with no own moves can increase the remaining length.
    def tag(v):
        return app(lam(o.a, x), v)

    m = o.marker(r, o.c)
    a, v = arr(o.c, tag(m)), arr(o.c, m)
    u = app(x, lam(o.c, lift(tag(v))))
    ctx = (o.h,)
    declared = plug(o, r, lift(a), x)
    result = plug(o, r, a, u)
    assert inst(declared, u) == ref['beta'](declared, u) == result
    lit = o.literal
    assert lit.ep((a,) + ctx, declared, o.a)
    assert lit.ep(ctx, result, o.a)
    # D conversion to a is witnessed by v. R cannot assign a itself.
    assert v in ref['closure'](a) and v in lit.types(ctx, u)
    assert a not in lit.types(ctx, u) and lit.ep(ctx, u, a)
    assert search(o, declared, ctx=(a,) + ctx) == 1
    assert search(o, u) == 0 and search(o, result) == 2
    # Even a pure identification can fail the bound if a declaration
    # only reduces TO the merged one. Use two different variables here.
    separate = arr(plug(o, r, lift(a, 2), y), plug(o, r, lift(a, 2), x))
    merged = arr(declared, declared)
    assert inst(separate, x) == ref['beta'](separate, x) == merged
    for ctx0, term, length in [((lift(a), a) + ctx, separate, 1),
                               ((a,) + ctx, merged, 1), ((v,) + ctx, merged, 2)]:
        assert lit.ep(ctx0, term, o.a)
        assert search(o, term, ctx=ctx0) == length
    stats['identified'] += 1
    origin = mark(o, r, a, u)
    o.exact(origin)
    assert search(o, origin) == 0 and erase(origin) == (result, 1)
    stats['misaligned'] += 1


def at(o, r, v, on):
    # In H, X:C, w:a. A reduces to V. The initial request returns V.
    a = arr(o.c, app(lam(o.a, x), v))
    target = arr(o.c, v)
    u = app(z, lam(o.c, lift(target)))
    return (mark if on else plug)(o, r, a, u)


def program(o, r, word, on):
    v = app(y, x)
    for letter in word:
        if letter == 'c':
            v = arr(o.c, v)
        elif letter == 'p':
            v = wrap(o, o.a, v)
        elif letter == 'i':
            v = app(lam(o.a, x), v)
        else:
            assert letter == 'm'
            v = at(o, r, v, on)
    return lam(o.a, at(o, r, v, on))


def recursions(o, r, stats, limit):
    cat = arr(o.c, o.c)
    ctx = (o.a, o.c, o.h)
    assert o.batch.valid(ctx) == (1, 0)
    for n in range(limit+1):
        for word in product('cpim', repeat=n):
            src = program(o, r, word, True)
            dst = program(o, r, word, False)
            q, changes = erase(src)
            assert q == dst and changes >= 1
            for op in (src, dst):
                assert o.batch.ep((o.h,), lam(o.c, op), cat).yes
            # Open template, then exactly the next recursive function at X.
            w0 = delayed(o, dst)
            w1 = delayed(o, dst, 1)
            call = app(w0, o.a)
            first = weak(call)
            opened = ref['beta'](ref['beta'](dst, w1)[2], o.a)
            assert first == opened
            assert search(o, src[2], ctx=ctx) == 0
            length = search(o, dst[2], ctx=ctx)
            assert search(o, first) == length
            expected = 1 + ''.join(word).split('i')[-1].count('m')
            assert length == expected, (word, length, expected)
            stats['recursive_' + str(length)] += 1
            stats['open_marked'] += changes
            # Directly unmask an already exposed stage of the original loop.
            original = weak(app(delayed(o, src), o.a))
            assert search(o, original) == 0
            assert erase(original)[0] == first
            stats['direct'] += 1


def closed(stats):
    # The three-sort instance of the universal test. Here A=e, a=e, b=x.
    o = Observer(ALL)
    e, r = o.a, ('s', G)
    facts = {(E, E), (G, G), (E, E, E), (E, E, Q), (G, Q, E)}
    code = sum(1 << relations(6).index(f) for f in facts)
    lit, fast = Literal(6, code), Batch(6, [code])
    g = arr(e, arr(e, e))
    t = app(y, x, x)
    i = app(x, e, app(lam(e, x), e))
    j = app(x, e, e)
    u = app(lam(e, arr(e, t)), e)
    v = arr(e, i)
    meet = arr(e, j)
    assert meet in ref['steps'](u) and meet in ref['steps'](v)
    assert v not in ref['closure'](u) and u not in ref['closure'](v)
    assert v not in lit.types((u, g), x)
    src = pi(g, pi(u, mark(o, r, lift(v), x)))
    dst = pi(g, pi(u, plug(o, r, lift(v), x)))
    assert erase(src) == (dst, 1) and dst in ref['steps'](src)
    assert search(o, src, ctx=()) == 0 and search(o, dst, ctx=()) == 1
    for m in ref['closure'](src):
        assert lit.ep((), m, e) and fast.ep((), m, e).yes
        stats['closed_positive'] += 1


def diagonal(o, r, stats):
    # Ask for exactly the same move via F F, behind a projection.
    # In H,z:a use H (λ_:C.z z) as the argument to the identity.
    u = app(y, lam(o.c, app(y, y)))
    b = wrap(o, o.a, mark(o, r, o.c, u))
    f = lam(o.a, b)
    g, count = erase(f)
    assert count == 1
    start = ref['beta'](g[2], g)
    assert start == inst(g[2], g)
    assert retained(o)(start) == 0 and search(o, start) == 'repeat'
    assert search(o, inst(f[2], f)) == 0
    assert not o.literal.types((o.a, o.h), app(x, x))
    stats['untyped_loops'] += 1


if __name__ == '__main__':
    beta.MAX_NODES = 180000
    counts = Counter()
    closed(counts)
    project_trials(counts)
    for palette in TABLES + [ALL]:
        machine = Observer(palette)
        shortcut(machine, palette, counts)
        for letter in sorted(palette & GUARD):
            guard = 's', letter
            poly(machine, guard, counts)
            mismatch(machine, guard, counts)
            barriers(machine, guard, counts)
            diagonal(machine, guard, counts)
            recursions(machine, guard, counts, 2)
    print(dict(sorted(counts.items())))
