"""Two falsification tests for the finite expansion argument of Route A."""
import json
from unittest.mock import patch

from audit import Literal, ref
from beta import head_step, inst, lift, steps
from checker import Batch, check_term, relations, support
from loops import S, x, y, app, arr, lam, pi, loop
from predicate import B, R, RP
from trace import mark


def run(t, stop, limit=150):
    """Follow head steps only. Compare each substitution with the other checker."""
    for i in range(limit + 1):
        if stop(t):
            return t, i
        u = head_step(t)
        assert u is not None and u == head_step(t, ref['beta']), i
        t = u
    raise AssertionError("head cutoff, no verdict")


def wrap(op, ctx, t):
    for a in ctx:  # newest first
        t = op(a, t)
    return t


def stage(k, op):
    """State i chooses argument i out of k+1. One early copy survives."""
    states = [wrap(lam, [S]*(k+1), ('v', k-i)) for i in range(k+1)]
    d = wrap(arr, [S]*(k+1), S)
    ty = arr(d, pi(S, arr(arr(x, x), S)))
    # A contracts under two binders to the type of the polymorphic identity.
    a = pi(S, pi(x, app(lam(S, x), y)))
    identity = lam(S, lam(x, x))
    # t:ty, s:d, b:e, f:b→b, u:A, v:e, g:(e→A)→e
    t, b, u, v = (('v', j) for j in (6, 4, 2, 1))
    test = app(x, lam(S, lift(u)))
    tail = arr(test, arr(b, app(t, states[0], v, lam(v, x))))
    product = pi(S, pi(arr(arr(S, a), S), tail))
    final = app(lift(op, 4), a, lam(a, arr(S, product)), identity)
    # t:ty, s:d, b:e, f:b→b. The fourth argument changes type with b.
    t = ('v', 3)
    forward = []
    for i in range(k):
        if i == 0:
            fresh = app(t, states[0], y, x)
            forward.append(app(t, states[1], fresh, lam(fresh, x)))
        else:
            forward.append(app(t, states[i+1], y, x))
    body = lam(d, lam(S, lam(arr(x, x), app(('v', 2), *forward, final))))
    return ty, body, states


@patch('beta.MAX_NODES', 120000)
def machines():
    facts = relations(2)
    bits = sum(1 << facts.index(q) for q in [(0,0), (0,0,0)])
    codes = [i for i in range(4096) if i & bits == bits]
    batch = Batch(2, codes, queries=60000)
    count = 0
    longest = 0
    for k in (1, 2, 3, 4):
        target, body0, selectors = stage(k, x)
        # z:B stays free in the operator until one of the two calls p z.
        p = lam(B, app(loop(body0, result=target), selectors[0], S, lam(S, x)))
        batch.clear()
        assert batch.ep((), p, arr(B, S)).yes == batch.all
        for op in (RP, R):
            ty, body, states = stage(k, op)
            fn = lam(ty, body)
            seeds = [loop(body, i, result=ty) for i in range(k+2)]
            batch.clear()
            assert batch.ep((), fn, arr(ty, ty)).yes == batch.all
            for i, seed in enumerate(seeds):
                check_term(seed, 0, 2)
                assert batch.ep((), seed, ty).yes == batch.all
                if i <= k:
                    run(seed, lambda s: s == app(fn, seeds[i+1]))

            def start(t):
                return app(t, states[0], S, lam(S, x))

            def observed(t):
                return t[0] == 'pi'

            source = start(seeds[0])
            assert head_step(app(p, op), ref['beta']) == source
            assert batch.ep((), source, S).yes == batch.all
            closed, used = run(source, observed)
            longest = max(longest, used)
            assert closed == arr(S, inst(closed[2], S))
            # Every earlier frontier gets stuck on the recursion variable.
            opened = x
            for depth in range(k+1):
                stuck, _ = run(start(opened), lambda t: head_step(t) is None)
                assert stuck[1][1] == app(x, states[depth])
                opened = app(fn, opened)
            first, _ = run(start(opened), observed)
            assert first == arr(S, inst(first[2], S))
            assert batch.ep((ty,), first, S).yes == batch.all
            # The full endpoint has two seeds at DIFFERENT indices. Keep the
            # earlier one open to check the actual residual expansion path.
            done = app(app(fn, seeds[-1]), states[-1], start(x), lam(start(x), x))
            pattern, _ = run(done, observed)
            assert inst(pattern, seeds[1]) == closed
            deeper = seeds[-1]
            for _ in range(k):
                deeper = app(fn, deeper)
            filled = inst(first, seeds[-1])
            assert closed != filled and inst(pattern, deeper) == filled
            assert batch.ep((), closed, S).yes == batch.all
            assert batch.ep((), inst(closed[2], S), S).yes == batch.all
            assert batch.ep((), filled, S).yes == batch.all
            count += len(codes)
    return count, longest


def cuts(t, depth=0):
    """Replace each closed non-normal occurrence by the same fresh variable, one at a time."""
    if len(t) == 2 or next(steps(t), None) is None:
        return
    if support(t) == 0:
        yield ('v', depth)
    op, a, b = t
    for u in cuts(a, depth):
        yield op, u, b
    for v in cuts(b, depth + (op != '@')):
        yield op, a, v


def before_product(t):
    counts = []
    while t[0] == '@':
        n = 0
        for u in cuts(t):
            check_term(u, 1, 1)
            v, _ = run(u, lambda w: head_step(w) is None)
            while v[0] == '@':
                v = v[1]
            assert v == x
            n += 1
        counts.append(n)
        later = head_step(t)
        assert later is not None and later == head_step(t, ref['beta'])
        t = later
    assert t[0] == 'pi'
    return counts


@patch('beta.MAX_NODES', 120000)
def capture():
    # In Y:e, D(Y) = Πt:Y. mark(T₀) uses Y as its dummy domain.
    payload = pi(x, mark(loop()))
    helper = lam(S, payload)
    helper_ty = arr(S, S)
    g = arr(B, S)
    batch = Batch(1, [3], queries=60000)
    assert batch.ep((), helper, helper_ty).yes

    def make(mode, data=payload):
        # h:e→e, z:B, a:e, k:(G→e)→e, F:G.  D(F z) is under λF.
        arg = S if mode == 'independent' else app(x, ('v', 3))
        cell = app(('v', 4), arg) if mode == 'open' else inst(data, arg)
        tail = pi(arr(arr(g, S), S), app(x, lam(g, arr(cell, ('v', 2)))))
        return lam(B, app(x, S, lam(S, arr(S, tail)), S))

    p = make('literal')
    generic = make('open')
    assert batch.ep((), p, arr(B, S)).yes
    assert batch.ep((helper_ty,), generic, arr(B, S)).yes
    assert not list(steps(generic))
    original = app(p, R)
    generic_call = app(generic, R)
    lifted = inst(generic_call, helper)
    assert original in steps(lifted) and original in ref['steps'](lifted)
    product = lambda t: t[0] == 'pi'
    opened, _ = run(generic_call, product)
    actual, _ = run(original, product)
    assert batch.ep((helper_ty,), opened, S).yes
    supplied = inst(opened, helper)
    assert actual != supplied and actual in ref['steps'](supplied)
    assert batch.ep((), actual, S).yes
    other, _ = run(app(p, RP), product)
    assert batch.ep((), inst(other[2], S), S).yes

    def uses(t, i):
        if len(t) == 2:
            return t == ('v', i)
        return uses(t[1], i) or uses(t[2], i + (t[0] != '@'))

    def bound_redex(t, i):
        if len(t) == 2:
            return False
        return ((t[0] == '@' and t[1][0] == 'lam' and uses(t[1], i))
                or bound_redex(t[1], i) or bound_redex(t[2], i + (t[0] != '@')))

    def tied_to_input(t, i=0):
        if len(t) == 2:
            return True
        if not uses(t, i):
            return next(steps(t), None) is None
        return tied_to_input(t[1], i) and tied_to_input(t[2], i + (t[0] != '@'))

    # An independent loop can be replaced wholesale by an outer variable.
    assert tied_to_input(p[2]) and not tied_to_input(inst(payload, S))
    outs = set(steps(payload))
    assert outs and all(bound_redex(t, 0) for t in outs | {payload})
    counts = before_product(original)
    for data in outs:
        assert before_product(app(make('literal', data), R)) == counts
    # D(e) can be cut directly, retaining a normal predicate and a product.
    independent = app(make('independent'), R)
    assert any(u[0] == '@' and not list(steps(u[1]))
               and inst(u, inst(payload, S)) == independent
               and run(u, lambda v: head_step(v) is None)[0][0] == 'pi'
               for u in cuts(independent))
    return dict(marked_branches=len(outs), cuts_by_prefix=counts)


# A dependent call with a computed argument. Use P and L on fresh names to
# make the scopes of the two uses of equality visible, then use de Bruijn.
def bind(tag, params, body):
    for name, domain in reversed(params):
        body = tag, name, domain, body
    return body


def P(*xs):
    return bind('pi', xs[:-1], xs[-1])


def L(*xs):
    return bind('lam', xs[:-1], xs[-1])


def db(t, ctx=()):
    if isinstance(t, str):
        return 'v', ctx.index(t)
    if len(t) == 2:
        assert t[0] == 's'
        return t
    if len(t) == 4:
        kind, name, a, b = t
        return kind, db(a, ctx), db(b, (name,) + ctx)
    assert t[0] == '@'
    return app(db(t[1], ctx), db(t[2], ctx))


def arrow(a, b):
    return P(('_', a), b)


def eq(a, f, g):
    return P(('p0', arrow(a, S)), arrow(app('p0', f), app('p0', g)))


def refl(a, f):
    return L(('p0', arrow(a, S)), ('d', app('p0', f)), 'd')


def cont(a, f):
    return P(('arg', a), arrow(eq(a, f, 'arg'), S))


def computation(a, f):
    return arrow(cont(a, f), S)


def compose(f, cf, u, cu, family, bad=False):
    # Both calls in this example have domain e. Only the second is dependent.
    t = P(('i', S), family('i'))

    def k(g, w):
        return cont(family(w), app(g, w))

    left = app('p', L(('h', t), k('h', u)), 'k')
    use = app('q', L(('w', S), k('g', 'w')), left)
    result = app('g', 'v')
    send = app(left if bad else use, result, refl(family('v'), result))
    arg = L(('v', S), ('q', eq(S, u, 'v')), send)
    fun = L(('g', t), ('p', eq(t, f, 'g')), app(cu, arg))
    return L(('k', k(f, u)), app(cf, fun))


def dependent():
    # Generic declarations and the corresponding closed normal supply.
    spec = Literal(1, 3)
    ctx, names, supply = (), (), []
    checks = 0

    def evaluate(t):
        for actual in reversed(supply):
            t = inst(t, actual)
        return t

    def add(name, ty, actual):
        nonlocal ctx, names, checks
        target = db(ty, names)
        check_term(actual, 0, 1)
        assert not list(steps(actual)) and not list(steps(target))
        assert spec.sorted(ctx, target)
        # The actual need only have a convertible assignment.
        assert spec.types((), actual) & ref['closure'](evaluate(target))
        ctx, names = (target,) + ctx, (name,) + names
        supply.append(actual)
        checks += 1

    def cast(name, ty, term, desired):
        # Normal neutral with a head-only path back to the original term.
        old = db(ty, names)
        dom = wrap(pi, ctx, old)
        src = wrap(lam, ctx, db(term, names))
        add(name, arrow(from_db(dom), desired), lam(dom, app(x, *supply)))
        return app(name, from_db(src))

    def from_db(t, vs=()):
        if t[0] == 's':
            return t
        if t[0] == 'v':
            return vs[t[1]]
        if t[0] == '@':
            return app(from_db(t[1], vs), from_db(t[2], vs))
        n = 'local' + str(len(vs))
        return t[0], n, from_db(t[1], vs), from_db(t[2], (n,) + vs)

    def leaf(name, t, actual):
        add(name, t, actual)
        code = L(('k', cont(t, name)), app('k', name, refl(t, name)))
        ty = computation(t, name)
        return cast('let'+name, ty, code, ty)

    pair = lambda z: arrow(z, z)
    poly = lam(S, lam(x, x))
    ident = lam(S, x)
    cf = leaf('f', P(('u', S), pair('u')), poly)
    ci = leaf('i0', arrow(S, S), ident)
    ct = leaf('t', S, S)
    u = app('i0', 't')
    cu = compose('i0', ci, 't', ct, lambda _: S)
    # Make the nested code neutral before using it on a continuation.
    cu = cast('argC', computation(S, u), cu, computation(S, u))
    e = app('f', u)
    code = compose('f', cf, u, cu, pair)
    wrong = compose('f', cf, u, cu, pair, bad=True)
    assert not spec.types(ctx, db(wrong, names))
    a = pair(u)
    target = pair(S)
    e1 = cast('change', a, e, target)
    code1 = cast('changeC', computation(a, e), code, computation(target, e1))
    out = db(code1, names)
    assert not list(steps(out))
    assert db(computation(target, e1), names) in spec.types(ctx, out)
    literal = app(poly, app(ident, S))
    end, n = run(app(evaluate(out), x), lambda t: head_step(t) is None)
    assert end[1] == app(x, literal)
    assert run(app(end[2], S, x), lambda t: head_step(t) is None)[0] == x
    return checks, n


if __name__ == '__main__':
    print(json.dumps(dict(status="PASS", casts_and_steps=dependent(),
                          capture=capture(), cases_and_longest=machines())))
