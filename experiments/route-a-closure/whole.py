"""Alternating calls: a recurring whole-argument mismatch and open cuts.

From the repository root run python3.12 -B experiments/route-a-closure/whole.py.
All inputs are explicit finite de Bruijn terms. A bound gives no exclusion.
"""

import runpy
from collections import Counter
from functools import lru_cache
from itertools import product
from pathlib import Path

import beta
from audit import Literal, ref
from beta import head, inst, lift
from checker import Batch, check_term
from loops import S, app, arr, lam, loop, pi, x, y, z
from retention import CTX, I, call, g, h, look, make, prepare, slot, v
from specialize import paired_definitions
from supply import change, dev, join, node, norm, parts, scope, tagged, wh

J = arr(S, S)
F = arr(J, S)
R = pi(F, arr(app(x, I), S))
# In g,h and, nearest first, d,a,z,f.
K = lam(F, lam(app(x, I), pi(arr(app(y, I), S), app(v(3), S, lam(S, app(y, z))))))


def active(t, depth=0, hide=False):
    # With f = λl:★→★. ... the outer l sits at slot 0 before a.
    run = app(lift(g, depth + 1), S, lam(S, app(y, app(lift(h, depth + 2), lift(t, 2)))))
    return pi(arr(t, S), app(y, run) if hide else run)


def family(t, depth=0):
    return lam(J, active(lift(t), depth + 1, True))


def layer(t, depth=0):
    # t : R → ★, the new variable k receives both F(X) and h P(X).
    X = app(lift(t), x)
    return lam(R, app(x, family(X, depth + 1), app(lift(h, depth + 1), active(X, depth + 1))))


def step(t):
    return app(K, family(t), app(h, active(t)))


def recurring(i):
    return loop(layer(x, 1), index=i, result=arr(R, S))


def two(t):
    hidden = pi(arr(t, S), app(I, active(t)[2]))
    result = pi(
        arr(app(family(t), I), S),
        app(lift(g), S, lam(S, app(y, app(lift(h, 2), lift(active(t), 2))))),
    )
    return result, hidden


@lru_cache(None)
def advance(t):
    return look(look(t)[1])[1]


def verify_layer(stats):
    lit = Literal(1, 3)
    assert lit.ep(CTX, K, R)
    assert lit.ep((arr(R, S),) + CTX, layer(x, 1), arr(R, S))
    # An infinite run after instantiating Q need not reflect by itself.
    # In the open product P(Q) the domain Q→★ cannot take even one step.
    assert lit.types(CTX + (S,), call(active(z), arr(z, S)))
    for q in (app(I, S), app(I, active(S)), app(recurring(0), K)):
        p = active(q)
        assert look(p)[1] == q and head(p[1])[2] == S
        stats['domain_stops'] += 1
    for t in (S, arr(S, S), app(I, S)):
        shell, hidden = two(t)
        assert lit.ep(CTX, step(t), S)
        assert lit.ep(CTX, shell, S)
        assert lit.ep(CTX, hidden, S)
        assert head(step(t)) == shell
        assert head(shell[1][1]) == hidden
        assert hidden != active(t) and active(t) in ref['closure'](hidden)
        assert look(step(t)) == (shell[1], active(t))
        assert look(active(t)) == (arr(t, S), t)

    # The small C018 version is separately tested with two substitutions.
    batch = Batch(1, [3], cap=1)
    for i in range(5):
        start = app(recurring(i), K)
        nxt = app(recurring(i + 1), K)
        shell, hidden = two(nxt)
        check_term(start, 2, 1)
        assert batch.ep(CTX, start, S).yes
        assert head(start) == shell and head(shell[1][1]) == hidden
        assert look(start)[1] == active(nxt) and look(active(nxt))[1] == nxt
        assert prepare(start, CTX, Counter()) == start
        assert wh_gap(head(start))
        # Comparing domains first would exhaust every depth budget here.
        assert not beta.joins(shell[1][2], head(start)[2], 8)
        stats['small_stages'] += 1
        if i == 0:
            # Before, during and after the first delivery. Try all single
            # contractions, including ones under the first product.
            for src in (start, step(nxt), shell):
                moves = set(beta.steps(src))
                assert moves == set(ref['steps'](src))
                for m in moves:
                    for variant in (m, prepare(m, CTX, Counter())):
                        # A step inside the first product may remove its
                        # mismatch. Test two later deliveries instead.
                        val = advance(variant)
                        for _ in range(2):
                            assert wh_gap(head(val))
                            val = advance(val)
                            stats['future_gaps'] += 1
                    stats['preprocess'] += 1


def wh_gap(p):
    # A positive mismatch at a first product, never a head timeout.
    w0 = slot(p[2])
    target = inst(inst(w0[2], S), S)
    return head(p[1][1])[2][1][0] == 'lam' and head(target)[2][1][0] == '@'


def cuts(stats):
    # The same open variable need not receive the same filling twice.
    # It always receives an application with a head redex.
    lit = Literal(1, 3)
    batch = Batch(1, [3], cap=1)
    for n in range(5):
        for word in product(('static', 'delayed', 'head', 'whole'), repeat=n):
            t, u = arr(z, S), z
            for mode in reversed(word):
                t, u = make(t, u, mode), t
            ctx = CTX + (S,)
            batch.clear()
            assert batch.infer(ctx, call(t, u)).some()
            if n < 2:
                assert lit.types(ctx, call(t, u))
            tick = 0

            def replace(m, d=0):
                nonlocal tick
                if m == v(2 + d):
                    tick += 1
                    return app(I, S if tick % 2 else J)
                if len(m) == 2:
                    return m
                op, a, b = m
                return op, replace(a, d), replace(b, d + (op != '@'))

            a, b = replace(t), replace(u)
            assert tick >= 2
            for _ in word:
                t, u = u, look(t)[1]
                a, b = b, look(a)[1]
                stats['reflected'] += 1
            assert head(t) == arr(z, S) and head(u) == z
            assert head(a)[1] in (app(I, S), app(I, J)) and head(b) in (S, J)
            stats['cuts'] += 1
    # Dropping the open typing premise allows a redex to supply a product.
    p = active(S)
    assert not lit.types(CTX + (S,), call(p, z))
    assert lit.types(CTX, call(p, app(I, J)))
    assert look(p)[1] == S and head(app(I, J)) == J
    # A literal h U as a hole image supplies a whole site, hiding the move.
    ctx = CTX + (S,)
    t = pi(J, app(y, S, lam(S, app(y, v(4)))))
    assert lit.types(ctx, call(t, J)) and slot(t[2]) == v(4)
    assert look(pi(J, app(y, S, lam(S, app(y, app(v(3), S))))))[1] == S

    # Adding a free type tag only at visible whole-variable sites breaks β.
    def untagged(w):
        return lam(S, pi(J, app(z, S, lam(S, app(y, w)))))

    def tagged_at(a):
        return lam(S, lam(S, pi(arr(a, S), app(v(3), S, lam(S, app(y, v(3)))))))

    left, right = untagged(z), untagged(app(I, z))
    assert all(lit.ep(CTX, q, J) for q in (left, right))
    assert left in ref['closure'](right)
    assert not ref['closure'](tagged_at(S)) & ref['closure'](tagged_at(x))
    stats['negative_controls'] += 3


@lru_cache(None)
def dependencies(t):
    if type(t) is str:
        return 0
    if type(t) is int:
        return 1 << t
    return dependencies(t.a) | (dependencies(t.b) >> (t.op != 'app'))


def restrict(ctx, t):
    bits = dependencies(t)
    out = []
    while bits:
        a = ctx[len(out)] if bits & 1 else None
        if bits & 1:
            assert a is not None
        out.append(a)
        bits >>= 1
        if a is not None:
            bits |= dependencies(a)
    return tuple(out)


@lru_cache(None)
def infer(ctx, t):
    """Normalize assigned types only. Inputs are the finite operands."""
    if infer.cache_info().currsize > 300000:
        raise OverflowError('inference bound')

    def go(u, env=ctx):
        return infer(restrict(env, u), u)

    if type(t) is int:
        return norm(change(ctx[t], t + 1, 0, True))
    if type(t) is str:
        assert t == 'e'
        return t
    ty = go(t.a)
    if t.op == 'app':
        assert tagged(ty, 'pi') and ty.a == go(t.b)
        return norm(change(ty.b, t.b))
    assert ty == 'e'
    es = (t.a,) + ctx
    b = go(t.b, es)
    if t.op == 'pi':
        assert b == 'e'
        return 'e'
    assert t.op == 'lam' and go(b, es) == 'e'
    return node('pi', norm(t.a), b)


def pair_program(stats):
    p = runpy.run_path(str(Path(__file__).resolve().parents[1] / 'extra-argument/literal/probe.py'))
    ap, fn, prod, call2 = (p[k] for k in ('app', 'bind', 'pi', 'call'))

    def ar(t):
        return prod('_', t, 'e')

    def telescope(args, body):
        for label, ty in reversed(args):
            body = prod(label, ty, body)
        return body

    def h0(a):
        return ap('hh', a)

    def ret(b, z0, a):
        return ap('gg', ap(b, z0), fn([('dum', 'e')], ap(a, z0)))

    def make(t, b, z0):
        v0 = prod('b0', t, ap(b, 'b0'))
        inner = ret(b, z0, 'a0')
        point = prod('a0', v0, inner)
        aux = fn(
            [('w0', point)], ap('gg', ret(b, z0, h0(v0)), fn([('dum', 'e')], ap('w0', h0(v0))))
        )
        return point, aux

    i0 = fn([('it', 'e')], 'it')
    fi = ap('ff', i0)
    inputs = [('ff', ar(ar('e'))), ('bb', ar(fi)), ('zz', fi)]
    r0 = telescope(inputs, 'e')
    rp = telescope(inputs, ar(ap('kk', 'ff', 'bb', 'zz')))
    kk = [('kk', r0), ('ll', rp)]
    kvals = [fn(inputs, val) for val in make(fi, 'bb', 'zz')]
    base = list(paired_definitions(p, True))
    names = {'e': 'e'}

    @lru_cache(None)
    def expand(t):
        if type(t) is str:
            return names[t]
        if type(t) is int:
            return t
        return node(t[0], expand(t[1]), expand(t[2]))

    def read(t):
        return expand(p['compile_term'](t, ('gg', 'hh')))

    for key, term in base:
        if key in ('Delta', 'delta'):
            args = []
            while term[0] == 'lam':
                args.append((term[1], term[2]))
                term = term[3]
            for _ in range(2):
                args.append((term[1], term[2]))
                term = term[3]
            last = 'e' if key == 'Delta' else ar(ap('a', 'c', 'cp', 'kk', 'll'))
            arity = 2 if key == 'Delta' else 3
            term = fn(args[:arity], telescope(args[arity:] + kk, last))
        names[key] = read(term)
        assert not scope(names[key])
        infer((), names[key])
    ctx = (node('pi', 'e', node('pi', node('pi', 'e', 1), 'e')), node('pi', 'e', 0))
    for j, a in enumerate(ctx):
        assert infer(ctx[j + 1 :], a) == 'e'
    assert infer(ctx, read(kvals[0])) == norm(read(r0))
    assert infer(ctx, read(kvals[1])) == norm(read(ap(fn(kk[:1], rp), kvals[0])))

    def block(t, b):
        u, aux = make(t, b, h0(t))
        f = fn([('ell', ar('e'))], prod('a0', u[2], ap('ell', u[3])))
        return [f, aux, h0(u)]

    args = p['xx'] + [
        ('u', ap('sigmaDelta', 'x')),
        ('v', ap('sigmaDeltaP', 'x', 'xp', 'u')),
        ('c', ap('E', 'x', 'xp')),
        ('cp', ap('Ep', 'x', 'xp', 'c')),
    ]
    template = block(*(ap(call2(c, 'u', 'v', 'c', 'cp'), 'kk', 'll') for c in ('c', 'cp')))

    @lru_cache(None)
    def handler(i, second):
        if i:
            return p['plus'](handler(i - 1, second))
        return fn(args + kk, ap('ll' if second else 'kk', *template))

    @lru_cache(None)
    def terms(i):
        a, b = p['cpart'](i, False), p['cpart'](i, True)
        return tuple(
            ap(call2(c, handler(i, False), handler(i, True), a, b), *kvals) for c in (a, b)
        )

    def check_spine(t):
        op, *args0 = parts(t)
        ty = infer(ctx, op)
        for j, arg in enumerate(args0):
            ty = wh(ty)
            assert tagged(ty, 'pi') and norm(ty.a) == infer(ctx, arg), j
            ty = change(ty.b, arg)
        return wh(ty)

    @lru_cache(None)
    def stage(i):
        w, b = map(read, terms(i))
        assert check_spine(w) == 'e'
        tp = check_spine(b)
        assert tagged(tp, 'pi') and tp.b == 'e'
        cursor = w
        for _ in range(4 + 2 * i):
            op, arg, *other = parts(cursor)
            assert tagged(op, 'lam')
            cursor = join(change(op.b, arg), *other)
        assert join(*map(norm, parts(tp.a))) == join(*map(norm, parts(cursor)))
        seeds = terms(i + 1)
        f, aux, hu = block(*seeds)
        uut = read(hu[2])
        x0 = read(seeds[0])
        outside = wh(w)
        assert outside == read(make(ap(f, i0), aux, hu)[0])
        assert wh(b) == read(make(ap(f, i0), aux, hu)[1])
        return w, b, outside, uut, x0

    # Check the open one-step constructor with only X:★, B:X→★.
    ab = [('XX', 'e'), ('BB', ar('XX'))]
    f, aux, hu = block('XX', 'BB')
    u = hu[2]
    out, op = make(ap(f, i0), aux, hu)
    for tm in (u, out, aux, op, ap(kvals[0], f, aux, hu), ap(kvals[1], f, aux, hu)):
        infer(ctx, read(fn(ab, tm)))
    # Both parity cases of the base proof, still abstract in X,B.
    for point in (u, out):
        domain = point[2]
        base = fn([('pad', 'e')], ap(h0(point), h0(domain)))
        infer(ctx, read(fn(ab, base)))
        stats['open_bases'] += 1
    # Open form of one simultaneous layer. The nearest two variables
    # are B : X→★ then X : ★. Instantiate only after forming the layer.
    return stage, tuple(read(fn(ab, ap(k, f, aux, hu))) for k in kvals)


# The paired program uses the shared, fully expanded de Bruijn representation.
def up(t, d=1):
    return change(t, d, 0, True)


def hg(t):
    return join(1, t)


@lru_cache(None)
def observation(t, depth):
    if not depth:
        return None
    u = wh(t)
    if tagged(u, 'pi') or tagged(u, 'lam'):
        return (u.op, observation(u.a, depth - 1), observation(u.b, depth - 1))
    op, *args = parts(u)
    assert type(op) in (str, int)
    return (op, tuple(observation(a, depth - 1) for a in args))


def tail(t):
    # Read only the written g A (λd:★.a (h X)), dropping a,d.
    p = wh(t)
    assert tagged(p, 'pi')
    if not tagged(p.b, 'app') or not tagged(p.b.b, 'lam'):
        return None
    gg, _, fun = parts(p.b)
    assert gg == 1 and fun.a == 'e'
    var, z0 = parts(fun.b)
    assert var == 1 and parts(z0)[0] == 3
    arg = z0.b
    out = change(change(arg, 'e'), 'e')
    assert up(out, 2) == arg and up(hg(out), 2) == z0
    return out


def paired(stats, count=8):
    stage, layer0 = pair_program(stats)

    def active_at(j):
        w, _, _, u, _ = stage(j // 2)
        return u if j % 2 else w

    def passive(j):
        return wh(active_at(j)).a

    def assignment(j, arg):
        # Assignment of (h X_j)(h arg) before any optional reductions.
        return change(wh(active_at(j)).b, hg(arg))

    @lru_cache(None)
    def open_prefix(j, n):
        y0 = passive(j)
        if n == 0:
            return y0
        # Reduce exactly the body at b. Next reduce only the occurrence
        # in b (h Y), keeping the original first argument of g.
        body = wh(y0.b)
        frame, a1, fun = parts(body)
        assert frame == 1 and fun.a == 'e'
        assert fun.b == join(1, up(hg(passive(j + 1)), 2))
        assert a1 == up(assignment(j + 1, passive(j + 1)))
        nxt = open_prefix(j + 1, n - 1)
        lam0 = node('lam', 'e', join(1, up(hg(nxt), 2)))
        return node('pi', y0.a, join(frame, a1, lam0))

    def fill(expr, t0, b0):
        return change(change(expr.b, t0).b, b0)

    def step_head(t):
        op, arg, *more = parts(t)
        assert tagged(op, 'lam')
        return join(change(op.b, arg), *more)

    def cap(t):
        return join(*map(norm, parts(t)))

    @lru_cache(None)
    def inner(t):
        # Stop at each recursive application, even under a lambda.
        # The paired calls have eight arguments ending with K,K'.
        if type(t) in (str, int):
            return t
        spine = parts(t)
        if len(spine) == 9 and tagged(spine[0], 'lam'):
            return cap(t)
        return node(t.op, inner(t.a), inner(t.b))

    # Encode a label on the outer lambda of K using a fresh neutral
    # annotation head. The labelled syntax never goes into type inference.
    k = parts(stage(0)[0])[-2]
    marked = node('lam', join('label', k.a), k.b)
    assert norm(k) == k and norm(marked) == marked

    def stamp(t):
        *init, final_k, prime = parts(t)
        assert final_k == k
        return join(*init, marked, prime)

    def unfold(t):
        q = dev(t)
        assert q == step_head(t)
        # Four arguments of c, six of the operator, two channels.
        for _ in range(11):
            q = step_head(q)
        return inner(q)

    prev = None
    for i in range(count):
        current = tuple(map(cap, stage(i)[:2]))
        if prev:
            for j, (term, tpl) in enumerate(zip(prev, layer0, strict=True)):
                assert unfold(term) == fill(tpl, *current)
                stats['developments'] += 1
                actual = unfold(stamp(term))
                expected = fill(tpl, *map(stamp, current))
                if j == 0:
                    op, *args = parts(expected)
                    assert op == k and actual == join(marked, *args)
                    # Contracting this K drops its own label. The next
                    # selected pair must still have its separate labelled K.
                    assert step_head(actual) == step_head(expected)
                    assert tail(tail(actual)) == stamp(current[0]) != current[0]
                else:
                    assert actual == expected
                stats['labelled_developments'] += 1
        prev = current
    neutral = (1, 0)
    for _ in range(count):
        # Work in a deeper context with X and B replacing the two calls.
        fresh = tuple(norm(fill(up(q, 2), *neutral)) for q in layer0)
        extra = (
            node('pi', 0, 'e'),
            'e',
            node('pi', 'e', node('pi', node('pi', 'e', 1), 'e')),
            node('pi', 'e', 0),
        )
        assert infer(extra, fresh[0]) == 'e'
        assert infer(extra, fresh[1]) == node('pi', fresh[0], 'e')
        assert all(dev(t) == t for t in fresh)
        stats['normal_caps'] += 1
        neutral = fresh

    for i in range(count):
        w, _, p, u, t = stage(i)
        assert tail(w) == u and tail(u) == t
        assert t == stage(i + 1)[0]
        # The actual first A differs from P exactly under its binder.
        hidden = wh(p.a.a)
        assert tagged(hidden, 'pi') and hidden.a == u.a
        assert tagged(hidden.b, 'app') and tagged(hidden.b.a, 'lam')
        assert hidden.b.b == u.b and wh(hidden.b) == u.b
        assert u.a.a == t
        assert tagged(p.a, 'pi') and tagged(u.a, 'pi')
        assert tail(p.a) is None and tail(u.a) is None
        # Project one comparison through four domains. Each step has
        # at least one written product, including the A against V step.
        for initial in (w, u):
            left = initial
            right = p.a
            for _ in range(4):
                assert tagged(left, 'pi') or tagged(right, 'pi')
                left, right = wh(left).a, wh(right).a
                stats['projections'] += 1
            assert right == wh(t).a
            assert left == (t if initial == w else stage(i + 1)[2].a.a)
        stats['pairs'] += 1

    for n in range(2 * count + 1):
        lhs, rhs = active_at(0), open_prefix(0, n)
        for j in range(n + 1):
            assert lhs == active_at(j) and rhs == open_prefix(j, n - j)
            nxt = tail(lhs)
            assert nxt == active_at(j + 1)
            ret = assignment(j, rhs)
            assert parts(ret)[0] == 0 and ret.b.b == up(join(hg(rhs), hg(nxt)))
            # Every X_j gives one forced call, including the last X_n.
            stats['forced'] += 1
            # The domain comparison can reduce the declaration to X_{j+1}.
            if rhs.a != nxt:
                exposed = wh(rhs.a)
                assert exposed.a == nxt.a and wh(exposed.b) == nxt.b
            after = change(rhs.b, hg(nxt))
            assert after == (
                ret.a.b
                if n == j
                else join(
                    0,
                    assignment(j + 1, passive(j + 1)),
                    node('lam', 'e', up(join(hg(nxt), hg(tail(rhs))))),
                )
            )
            if n == j:
                assert tail(rhs) is None
                # The next demand can be stopped at the family application.
                assert wh(after) == join(
                    0,
                    assignment(j + 1, passive(j + 1)),
                    node('lam', 'e', up(join(hg(nxt), hg(passive(j + 1))))),
                )
                stats['stops'] += 1
            else:
                lhs, rhs = nxt, tail(rhs)
                # The opened Y_j gives the second call of a pair.
                stats['forced'] += 1
    for d in (2, 5, 8, 11):
        w0 = active_at(0)
        for v0 in (passive(0), active_at(1), passive(1)):
            assert observation(w0, d) == observation(v0, d)
            stats['trees'] += 1
    stats['nodes'] = node.cache_info().currsize


if __name__ == '__main__':
    stats = Counter()
    verify_layer(stats)
    cuts(stats)
    paired(stats)
    print(dict(sorted(stats.items())))
