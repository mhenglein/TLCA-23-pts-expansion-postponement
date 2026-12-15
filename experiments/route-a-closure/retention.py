"""Test the two alternating calls from notes/route-a-retention.md.

Convergence checks below use explicit positive paths or complete literal
closures. Terms are de Bruijn tuples. A bound reached is inconclusive.
"""
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path
import runpy

import beta
from audit import Literal, ref
from beta import head, inst, lift
from checker import Batch, check_term
from demand import Game, code_for
from loops import S, app, arr, lam, pi, x, y, z

H = pi(S, x)
G = pi(S, arr(arr(S, x), S))
CTX = (G, H)
g, h = x, y
I = lam(S, x)


def v(k):
    return ('v', k)


def refhead(t):
    # Separate substitution from experiments/pair-witness/probe.py.
    args = []
    for _ in range(500):
        if t[0] == '@':
            args.append(t[2])
            t = t[1]
        elif t[0] == 'lam' and args:
            t = ref['beta'](t[2], args.pop())
        else:
            return app(t, *reversed(args))
    raise beta.Limit('head')


def call(t, u):
    return app(h, t, app(h, u))


def slot(a):
    # The prefix and the annotation may themselves be parameters.
    if a[0] != '@' or a[2][0] != 'lam':
        return None
    b = a[2][2]
    return b[2] if b[:2] == ('@', y) else None


def drop(t):
    return inst(inst(t, S), S)


def prepare(t, ctx, stats, naive=False):
    """Read the original annotations, then edit products from the inside out."""
    if len(t) == 2:
        return t
    op, a, b = t
    if op == '@':
        return app(prepare(a, ctx, stats, naive), prepare(b, ctx, stats, naive))
    body = prepare(b, (a,) + ctx, stats, naive)
    w = slot(body) if op == 'pi' else None
    if w and w[0] == '@' and w[1][0] == 'v' and w[1][1] >= 2:
        p, u = w[1][1] - 2, drop(w[2])
        decl = head(lift(ctx[p], p + 1))
        given = head(a)
        assert decl[0] == given[0] == 'pi'
        # The declared result family matters when p itself is supplied.
        expected = u if naive else inst(decl[2], u)
        a = pi(expected, given[2])
        stats['edits'] += 1
    elif w and w[0] == 'v' and w[1] >= 2:
        j = w[1] - 2
        given = head(a)
        assert given[0] == 'pi'
        a = pi(lift(ctx[j], j + 1), given[2])
        stats['supplied'] += 1
    return op, a, body


def look(t):
    # One half of the attack. Read the first product, with no step inside.
    p = head(t)
    assert p == refhead(t) and p[0] == 'pi' and p[2][1][1] == lift(g)
    w = slot(p[2])
    assert w and w[:2] == ('@', lift(h, 2))
    return p[1], drop(w[2])


def tag(u, n):
    for _ in range(n):
        u = app(I, u)
    return u


def make(v1, u, style):
    """Construct the previous type from the next two. Free names g,h."""
    cod = inst(head(v1)[2], app(h, u))
    # The selected kind changes the OPEN product template only.
    if style in ('static', 'delayed'):
        a = tag(v1, int(style == 'delayed'))
        stored = app(h, tag(u, int(style == 'delayed')))
        return pi(a, app(lift(g), lift(cod), lam(S, app(y, lift(stored, 2)))))
    # Abstract the call itself. For these controls the codomain family
    # needed for the argument can be nonconstant.
    if style == 'whole':
        a = lift(v1)
        body = pi(a, app(lift(g, 2), lift(inst(lift(head(v1)[2], 1, 1), x)),
                         lam(S, app(y, z))))
        return app(lam(u, body), app(h, u))
    if style == 'head':
        a = lift(v1)
        b = inst(lift(head(v1)[2], 1, 1), app(x, lift(u)))
        body = pi(a, app(lift(g, 2), lift(b),
                         lam(S, app(y, app(z, lift(u, 3))))))
        return app(lam(H, body), h)
    raise ValueError(style)


def chain(word):
    t, u = arr(S, S), S
    for s in reversed(word):
        t, u = make(t, u, s), t
    return t, u


def walk(t, u, count, sync=False):
    for _ in range(count):
        a, w = look(t)
        if sync:
            assert a[0] == 'pi' and a[1] == w
        # Direct substitution in the assigned type of h t applied to h u.
        ret = ref['beta'](refhead(t)[2], app(h, u))
        assert ret[:1] == ('@',) and ret[1][1] == g
        assert ret[2] == lam(S, lift(call(u, w)))
        t, u = u, w
    assert head(t) == arr(S, S) and head(u) == S


def source(t, u):
    p = head(t)
    out = inst(p[2], app(h, u))
    return pi(arr(arr(S, out), S), app(x, lam(S, lift(call(t, u), 2))))


def paths(stats):
    lit = Literal(1, 3)
    batch = Batch(1, [3], cap=1)
    for n in range(5):
        for word in product(('static', 'delayed', 'whole', 'head'), repeat=n):
            t, u = chain(word)
            root = source(t, u)
            check_term(root, 2, 1)
            batch.clear()
            assert batch.ep(CTX, root, S).yes, word
            assert Game(1, [3], cap=1).query(CTX, root, 0, 1)
            walk(t, u, n)
            if n <= 1:
                assert lit.ep(CTX, root, S)
            if 'whole' not in word:
                a, b = (prepare(r, CTX, stats) for r in (t, u))
                walk(a, b, n, True)
                stats['aligned'] += 1
            stats['pairs'] += 1
            stats['moves'] += n


def dynamic(stats):
    # F:★→★, p:(ΠX:★.F X), X:★. The parameter p will be set to h.
    fty = arr(S, S)
    pty = pi(S, app(y, x))
    ctx = (S, pty, fty) + CTX
    a = arr(app(z, x), S)
    t = pi(tag(a, 1), app(v(4), S, lam(S, app(y, app(v(3), z)))))
    lit = Literal(1, 3)
    good = prepare(t, ctx, stats)
    bad = prepare(t, ctx, stats, True)
    assert lit.ep(ctx, t, S) and lit.ep(ctx, good, S)
    assert good in ref['closure'](t)
    assert not lit.ep(ctx, bad, S)
    assert not (ref['closure'](t) & ref['closure'](bad))
    for u in (S, H, tag(S, 1), arr(S, S)):
        for extra in range(3):
            f = tag_fn(I, extra)
            decl = inst(inst(inst(good, lift(u, 2)), lift(h)), f)
            called = app(lam(fty, lam(pty, lam(S, good))), f, h, u)
            assert lit.ep(CTX, called, S)
            assert head(called) == decl
            dom, arg = look(called)
            assert arg == u and dom[0] == 'pi'
            # Stop at u, even when u itself is a redex.
            target = dom[1]
            for _ in range(extra + 1):
                target = beta.head_step(target, ref['beta'])
            assert target == arg
            stats['parameter'] += 1

    # A whole argument z is different. Even knowing that it came from h u
    # does not give a head path from its declared type to u.
    u = tag(S, 1)
    template = pi(arr(S, S), app(v(2), S, lam(S, app(y, z))))
    supplied = app(lam(S, template), app(h, u))
    assert lit.ep(CTX, supplied, S)
    p, arg = look(supplied)
    assert arg == u and p[1] == S and arg not in ref['closure'](p[1])
    assert prepare(supplied, CTX, stats) == supplied
    stats['whole_gap'] += 1

    # Same phenomenon when the received type really has another call.
    # The binder type hides it and reaches the active type only internally.
    u, _ = chain(('static',))
    hidden = pi(u[1], app(lam(S, lift(u[2])), S))
    assert u in ref['closure'](hidden) and lit.ep(CTX, app(h, u), hidden)
    assert hidden not in lit.types(CTX, app(h, u))
    template = pi(arr(lift(hidden), S), app(v(2), S, lam(S, app(y, z))))
    supplied = app(lam(hidden, template), app(h, u))
    assert lit.ep(CTX, supplied, S)
    dom, arg = look(prepare(supplied, CTX, stats))
    assert dom[1] == hidden and arg == u and head(hidden) != head(u)
    assert slot(head(hidden)[2]) is None and slot(head(u)[2])
    stats['whole_gap'] += 1

    # Supply the declaration and the whole call together.
    paired = pi(arr(y, S), app(v(3), S, lam(S, app(y, z))))
    f = lam(S, lam(x, paired))
    for u in (tag(S, 1), H, chain(('delayed', 'head'))[0]):
        raw = app(f, u, app(h, u))
        assert Batch(1, [3]).ep(CTX, raw, S).yes
        dom, arg = look(prepare(raw, CTX, stats))
        assert dom[1] == arg
        stats['shared'] += 1

    # The written T can mention either local. When preparing the
    # earlier domain use the specialization at ★, never a free index.
    for a, val in ((S, x), (arr(S, S), y)):
        t = app(lam(a, S), val)
        root = pi(arr(S, S), app(y, S, lam(S, app(y, app(v(3), t)))))
        assert lit.ep(CTX, root, S)
        edited = prepare(root, CTX, stats)
        # The second raw edit inserts a sort where a function was expected.
        assert lit.ep(CTX, edited, S) == (a == S)
        assert ref['closure'](root) & ref['closure'](edited)
        dom, arg = look(edited)
        assert dom[1] == arg and S in ref['closure'](arg)
        stats['captured'] += 1


def tag_fn(t, n):
    for _ in range(n):
        t = app(lam(arr(S, S), x), t)
    return t


def templates(guard):
    # V = Πb:X.B b in X:★, B:X→★, with g and h older.
    vr = pi(y, app(y, x))
    wh = app(v(3), y)

    def ret(q):
        return app(z, app(x, wh), lam(guard, lift(app(q, wh))))

    active = pi(vr, app(v(3), lift(app(x, wh)), lam(guard, app(y, lift(wh, 2)))))
    vh = app(v(3), vr)
    shift = lam(active, app(v(3), lift(ret(vh)), lam(guard, app(y, lift(vh, 2)))))
    left = app(v(3), active, vh)
    right = app(v(3), vr, wh)
    return active, vr, shift, left, right, ret(vh)


def handlers(stats):
    active, vr, shift, left, right, end = templates(S)
    ctx = (arr(x, S), S) + CTX
    wh = app(v(3), y)
    lit = Literal(1, 3)
    assert lit.ep(ctx, active, S) and lit.ep(ctx, vr, S)
    assert lit.ep(ctx, shift, arr(active, S))
    # Check the actual application at the domain and the other direction.
    assert lit.ep(ctx, left, end) and lit.ep(ctx, right, app(x, wh))
    stats['handler_checks'] += 5
    # Guarding the delayed call by a sort forcing a product also defeats
    # the open template, because B (h X) has a variable head.
    r = ('s', 2)
    spec = Literal(3, code_for(3, {(0, 0), (2, 2), (0, 0, 0),
                                  (0, 0, 1), (2, 1, 0)}))
    site = lam(r, app(y, lift(wh, 2)))
    assert not spec.types((vr,) + ctx, site)
    assert spec.types((vr,) + ctx, lam(S, site[2]))
    stats['blocked_guard'] += 1


def tables_test(stats):
    from hunt import tables
    for n in (2, 3, 4):
        codes = tables(n)
        b = Batch(n, codes, cap=1)
        game = Game(n, codes, cap=1)
        for r in range(1, n):
            guard = ('s', r)
            # G = ΠX:★. (r→X)→★. Select all tables admitting this declaration.
            gtype = pi(S, arr(arr(guard, x), S))
            ctx = (arr(x, S), S, gtype, H)
            bits = game.bits
            formed = 0
            for p, k, c, l, a in product(range(n), repeat=5):
                formed |= (bits[r, p] & bits[p, 0, k] & bits[0, c] &
                           bits[k, c, l] & bits[0, a] & game.pairs.get((a, l), 0))
            base = bits[0, 0] & bits[0, 0, 0]
            use = base & formed
            valid, unsure = b.valid(ctx)
            assert valid & base == use and not (unsure & base)
            left, right, action, bridge, passive, full = templates(guard)
            assert game.query(ctx, left, 0, use) == use
            assert game.query(ctx, right, 0, use) == use
            assert game.query(ctx, action, arr(left, S), use) == use
            assert b.ep(ctx, bridge, full).yes & use == use
            assert b.ep(ctx, passive, app(x, app(v(3), y))).yes & use == use
            # Impose the protected domain at the open site even without G.
            local = (right, arr(x, S), S, H)
            # local, newest first under the lambda = d, a, B, X, h.
            term = lam(guard, app(y, app(v(4), v(3))))
            permissible = 0
            for p in range(n):
                permissible |= bits[r, p] & game.pairs.get((p, 0), 0)
            query = arr(guard, app(y, app(v(3), z)))
            assert game.query(local, term, query, base) == base & permissible
            assert not (use & ~permissible)
            stats['tables_' + str(n)] += use.bit_count()
            stats['no_rule_' + str(n)] += (base & ~permissible).bit_count()
            b.clear()
        game.query.cache_clear()


def stages(stats):
    # Replay the two C053 calls with changed bodies. Opaque names for closed
    # parameters and discarded annotations, as in the original stage checker.
    probe = Path(__file__).resolve().parents[1] / 'extra-argument/literal/probe.py'
    mod = runpy.run_path(str(probe))
    ap, prod, fn = (mod[k] for k in ('app', 'pi', 'bind'))
    shift, hh = mod['shift'], mod['head']

    def H0(t):
        return ap('hh', t)

    def V(t, f):
        return prod('arg', t, ap(f, 'arg'))

    def D(t, f, q):
        return ap('gg', ap(f, H0(t)), fn([('dummy', 'e')], ap(q, H0(t))))

    def P(t, f):
        return prod('a', V(t, f), D(t, f, 'a'))

    def L(t, f):
        v1 = H0(V(t, f))
        return fn([('z', P(t, f))],
                  ap('gg', D(t, f, v1), fn([('dummy', 'e')], ap('z', v1))))

    @lru_cache(None)
    def handler(i, second):
        if i:
            return mod['plus'](handler(i-1, second))
        t = mod['hpart'](0, False, ('r', 'y'))
        args = []
        while t[0] == 'lam':
            args.append((t[1], t[2]))
            t = t[3]
        assert len(args) == 6 and t[:2] == ('pi', 'y')
        return fn(args, (L if second else P)(t[2], t[3][1]))

    @lru_cache(None)
    def pair(i):
        return tuple(mod['call'](mod['cpart'](i, j), handler(i, False),
                     handler(i, True), mod['cpart'](i, False),
                     mod['cpart'](i, True)) for j in (False, True))

    def read(t):
        return mod['compile_term'](t, ())

    for i in range(7):
        w, b = pair(i)
        t, f = pair(i+1)
        v1 = V(t, f)
        outer, n = hh(read(w), 64)
        under, m = hh(read(b), 64)
        assert outer == read(P(t, f)) and under == read(L(t, f))
        # The bad pair would feed h W_i instead of h V_{i+1}.
        for arg in (v1, w):
            ret = mod['subst'](outer[2], 0, read(H0(arg)))
            assert ret == read(D(t, f, H0(arg)))
        # The good pair reaches the next active call only if we voluntarily
        # open the returned B application. Leaving it closed is a legal stop.
        passive = read(v1)
        out = mod['subst'](passive[2], 0, read(H0(t)))
        assert out == read(ap(f, H0(t))) and out[0] == 'app'
        seen, k = hh(out, 64)
        a, r = pair(i+2)
        expected = ap('gg', D(a, r, H0(V(a, r))),
                      fn([('dummy', 'e')], ap(H0(t), H0(V(a, r)))))
        assert seen == read(expected)
        assert seen[2][2] == shift(read(ap(H0(t), H0(V(a, r)))), 1)
        assert (n, m, k) == (10+4*i, 10+4*i, 15+4*i)
        stats['stages'] += 1

    def observe(t, budget):
        # Depth is one per product, lambda or whole variable spine.
        if not budget:
            return None
        u, _ = hh(t, 64)
        if u is None:
            raise beta.Limit('observation')
        if isinstance(u, tuple) and u[0] in ('pi', 'lam'):
            return (u[0], observe(u[1], budget-1), observe(u[2], budget-1))
        args = []
        while isinstance(u, tuple) and u[0] == 'app':
            args.append(observe(u[2], budget-1))
            u = u[1]
        assert type(u) is int or u in ('hh', 'gg', 'e')
        return u, tuple(reversed(args))

    w0 = pair(0)[0]
    v1 = V(*pair(1))
    for depth in (2, 5, 8, 11):
        assert observe(read(w0), depth) == observe(read(v1), depth)
        stats['observations'] += 1

    # Second pass with actual syntax for every declaration. Infer R on the
    # original operands. Normalize assigned types, never the subjects.
    from supply import change, join, node, norm, parts, scope, tagged, wh
    from specialize import paired_definitions
    names = {'e': 'e'}

    @lru_cache(None)
    def infer(scope0, term):
        def go(u, local=scope0):
            return infer(local if scope(u) else (), u)
        if type(term) is str:
            assert term == 'e'
            return 'e'
        if type(term) is int:
            return norm(change(scope0[term], term+1, 0, True))
        a, b = term.a, term.b
        ty = go(a)
        if term.op == 'app':
            assert tagged(ty, 'pi') and ty.a == go(b)
            return norm(change(ty.b, b))
        assert ty == 'e'
        outer = (a,) + scope0
        inner = go(b, outer)
        if term.op == 'pi':
            assert inner == 'e'
            return 'e'
        assert term.op == 'lam' and go(inner, outer) == 'e'
        return node('pi', norm(a), inner)

    def expand(t):
        if type(t) is str:
            return names[t]
        if type(t) is int:
            return t
        return node(t[0], expand(t[1]), expand(t[2]))

    for key, term in paired_definitions(mod, True):
        names[key] = expand(read(term))
        assert not scope(names[key])
        infer((), names[key])
    ctx = (node('pi', 'e', node('pi', node('pi', 'e', 1), 'e')),
           node('pi', 'e', 0))
    for j, a in enumerate(ctx):
        assert infer(ctx[j+1:], a) == 'e'

    def check_spine(call):
        op, *args = parts(call)
        ty = infer(ctx, op)
        for arg in args:
            ty = wh(ty)
            assert tagged(ty, 'pi') and norm(ty.a) == infer(ctx, arg)
            ty = change(ty.b, arg)
        return wh(ty)

    for i in range(7):
        w, b = (expand(mod['compile_term'](u, ('gg', 'hh'))) for u in pair(i))
        assert check_spine(w) == 'e'
        bt = check_spine(b)
        assert tagged(bt, 'pi') and bt.b == 'e'
        # Unwrap i shifts, then consume the first four arguments of c0.
        z1 = w
        for _ in range(4+2*i):
            op, arg, *args = parts(z1)
            assert tagged(op, 'lam')
            z1 = join(change(op.b, arg), *args)
        assert join(*map(norm, parts(bt.a))) == join(*map(norm, parts(z1)))
        stats['full_pairs'] += 1
    stats['nodes'] = node.cache_info().currsize


if __name__ == '__main__':
    beta.MAX_NODES = 500000
    stats = Counter()
    paths(stats)
    dynamic(stats)
    handlers(stats)
    stages(stats)
    tables_test(stats)
    print(dict(sorted(stats.items())))
