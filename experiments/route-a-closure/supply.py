"""Test simultaneous substitution of a type X and an operation at X."""
from collections import Counter
from dataclasses import dataclass
from functools import cache
from pathlib import Path
from runpy import run_path
import json

from audit import Literal, ref
from beta import inst, lift
from challenge import raw
from functions import develop
from loops import S as E, app, arr, lam, pi, x, y, z
from specialize import paired_definitions
from transition import BASE, CTX, Q, R, code


def put(m, t, b, consume=True, depth=0):
    if m[0] == 's':
        return m
    if m[0] == 'v':
        j = m[1] - depth
        if j < 0:
            return m
        if j < 2:
            return lift((b, t)[j], depth)
        return 'v', m[1]-2
    op, a, v = m
    u = put(v, t, b, consume, depth+(op != '@'))
    if op == '@' and consume and a == ('v', depth) and b[0] == 'lam':
        return inst(lift(b, depth)[2], u)
    return op, put(a, t, b, consume, depth), u


OPEN = (arr(x, E), E) + CTX   # h, X:e, b:X→e


def clients():
    # T is a dependent product. Instantiating b calls its own parameter.
    t = pi(E, arr(x, arr(app(y, E), E)))
    b = lam(t, app(x, E, E, app(y, app(y, E))))
    return [(E, lam(E, x)), (arr(E, E), lam(arr(E, E), app(x, app(x, E)))),
            (pi(E, arr(x, x)), lam(pi(E, arr(x, x)), app(x, E, E))), (t, b)]


def falsify(lit):
    def delay(t):
        return app(lam(E, lift(t)), E)

    def reached(m, n):
        return n in ref['closure'](m)

    m = app(x, app(z, y))
    assert lit.ep(OPEN, m, E)
    # Returning X instead of e breaks the proposed development law.
    t = arr(E, E)
    b = lam(t, lam(E, app(y, x)))
    twice = app(x, m)
    assert lit.ep((), b, arr(t, t))
    assert lit.ep((arr(x, x), E) + CTX, twice, y)
    w = put(twice, t, b)
    assert not reached(develop(w), put(develop(twice), t, b))
    assert lit.ep(CTX, w, t) and lit.ep(CTX, develop(w), t)

    # Newly created calls are legal when their function is an unsupplied
    # variable. Only a new beta redex would spoil the development argument.
    a = lam(y, app(y, x))
    assert lit.ep(OPEN, a, arr(y, E))
    consumer = lam(t, app(x, E))
    q = put(a, t, consumer)
    assert q == lam(t, app(x, E)) and lit.ep(CTX, q, arr(t, E))

    # Check non-normal supplies with the binder kept exactly synchronized.
    v, f = clients()[-1]
    u = delay(v)
    g = lam(u, delay(f[2]))
    assert lit.ep(CTX, g, arr(u, E))
    assert arr(u, E) not in lit.types(CTX, f) and lit.ep(CTX, f, arr(u, E))
    for j in (m, pi(m, lift(m)), app(lam(arr(y, E), app(x, app(('v', 3), z))), x)):
        assert lit.ep(OPEN, j, E)
        assert reached(develop(put(j, u, g)), put(develop(j), v, f))

    # The proposed open pair F=b(h X), G=λz:F.Πk:((r→F)→e).k (λd:r.z).
    # A finite positive control supplies a visible F instead.
    for out, good in ((m, False), (arr(E, E), True)):
        k = arr(arr(R, out), E)
        consume = lam(out, pi(lift(k), app(x, lam(R, z))))
        assert lit.ep(OPEN, out, E)
        assert lit.ep(OPEN, consume, arr(out, E)) == good
        loose = Literal(3, code(BASE | {(2, 0, 0)}))
        assert loose.ep(OPEN, consume, arr(out, E))


def shared_input(lit, stages):
    # A separate private argument h S would need S convertible to each
    # successive open domain. Track the fresh variable at the bottom.
    inner = pi(y, app(y, x))
    f = arr(arr(R, inner), E)
    v = lam(R, app(('v', 3), lift(inner)))
    g = lam(f, app(x, lift(v)))
    t, b = y, x
    for i in range(stages):
        assert E in lit.types(OPEN, t)
        assert arr(t, E) in lit.types(OPEN, b)
        assert E in lit.types(OPEN, app(b, app(z, t)))
        if i:
            assert b[0] == 'lam' and b[1] == t
        end = t
        for _ in range(i):
            assert end[0] == end[1][0] == end[1][2][0] == 'pi'
            end = end[1][2][1]
        assert end == ('v', 1+i)
        if i+1 < stages:
            t, b = (put(lift(op, 2, 2), t, b) for op in (f, g))


def small(lit):
    counts = Counter()
    cases = clients()
    for t, b in cases:
        assert lit.ep(CTX, t, E) and lit.ep(CTX, b, arr(t, E))
    for n in (1, 3, 5, 7):
        for m in raw(n, 3):
            counts['terms'] += 1
            if not any(i in lit.types(OPEN, m) for i in (E, Q)):
                continue
            counts['typed'] += 1
            for t, b in cases:
                a = put(m, t, b, False)
                q = put(m, t, b)
                assert a == ref['beta'](ref['beta'](m, lift(b)), t)
                assert q in ref['closure'](a)
                assert put(develop(m), t, b) in ref['closure'](develop(q))
                if a != q:
                    counts['changed'] += 1
                for sort in (E, Q):
                    if sort in lit.types(OPEN, m):
                        assert lit.ep(CTX, q, sort)
                        counts['sortings'] += 1
                for u in ref['steps'](m):
                    assert put(u, t, b) in ref['closure'](q)
                    counts['steps'] += 1
    return dict(counts)


# Fully expand the closed paired code. Interning keeps repeated syntax shared.
# Indices are ints, sorts are strings. Only factory-built nodes are compared.
def scope(t):
    return t+1 if type(t) is int else 0 if type(t) is str else t.bound


@dataclass(frozen=True, eq=False, slots=True)
class Node:
    op: str
    a: object
    b: object
    bound: int


@cache
def node(op, a, b):
    if node.cache_info().currsize >= 500000:
        raise OverflowError('node limit')
    return Node(op, a, b, max(scope(a), scope(b) - (op != 'app')))


@cache
def change(t, value, depth=0, shift=False):
    if scope(t) <= depth:
        return t
    if type(t) is int:
        if shift:
            return t + value
        return change(value, depth, 0, True) if t == depth else t-1
    return node(t.op, change(t.a, value, depth, shift),
                change(t.b, value, depth+(t.op != 'app'), shift))


def tagged(t, op):
    return isinstance(t, Node) and t.op == op


@cache
def norm(t):
    if not isinstance(t, Node):
        return t
    a, b = norm(t.a), norm(t.b)
    if t.op == 'app' and tagged(a, 'lam'):
        return norm(change(a.b, b))
    return node(t.op, a, b)


def dtype(ctx, t):
    return infer(ctx if scope(t) else (), t)


@cache
def infer(ctx, t):
    # Exact R assignment with a normal result, used on normal operands only.
    if type(t) is int:
        return change(ctx[t], t+1, 0, True)
    if type(t) is str:
        assert t in ('e', 'r')
        return t
    s = dtype(ctx, t.a)
    if t.op == 'app':
        assert tagged(s, 'pi') and s.a == dtype(ctx, t.b)
        return norm(change(s.b, t.b))
    val = dtype((t.a,) + ctx, t.b)
    if t.op == 'lam':
        ty = node('pi', t.a, val)
        assert dtype(ctx, ty) == 'e'
        return ty
    assert t.op == 'pi' and val == 'e'
    if s == 'r':
        # The inner product then has the alternative formation (e,e,q).
        assert tagged(t.b, 'pi') and dtype((t.a,) + ctx, t.b.a) == 'e'
    else:
        assert s == 'e'
    return 'e'


def request(t, ctx):
    # Normalize only each comparison domain. Keep the codomain unchanged
    # at each application. The final result can be non-normalizing.
    f, *args = parts(t)
    ty = dtype(ctx, f)
    for a in args:
        ty = wh(ty)
        assert tagged(ty, 'pi') and norm(ty.a) == dtype(ctx, a)
        ty = change(ty.b, a)
    return wh(ty)


def join(f, *args):
    for arg in args:
        f = node('app', f, arg)
    return f


def parts(t):
    args = []
    while tagged(t, 'app'):
        args.append(t.b)
        t = t.a
    return [t] + args[::-1]


def wh(t):
    for _ in range(100):
        f, *args = parts(t)
        if not args or not tagged(f, 'lam'):
            return t
        t = join(change(f.b, args[0]), *args[1:])
    raise OverflowError('head limit')


@cache
def dev(t):
    if not isinstance(t, Node):
        return t
    if t.op == 'app' and tagged(t.a, 'lam'):
        return change(dev(t.a.b), dev(t.b))
    return node(t.op, dev(t.a), dev(t.b))


def attack(p, inputs, n):
    # T_i -> B_(i+1) (h T_(i+1)). Now bind the entire h call at once.
    ap, fn, prod, call = (p[key] for key in ('app', 'bind', 'pi', 'call'))
    t, b = (call(k, 'u', 'v', 'c', 'cp') for k in ('c', 'cp'))
    f = ap(b, ap('marker', t))
    k = prod('a', prod('dummy', 'r', f), 'e')
    cons = fn([('z', f)], prod('k', k, ap('k', fn([('dummy', 'r')], 'z'))))
    left, right = fn(inputs, f), fn(inputs, cons)

    def stage(i, second):
        return call(p['cpart'](i, second), left, right,
                    p['cpart'](i, False), p['cpart'](i, True))

    def compile_term(m):
        return p['compile_term'](m, ('marker',))

    terms = []
    for i in range(n+2):
        terms.append((stage(i, False), stage(i, True)))
        left, right = p['plus'](left), p['plus'](right)
    for i in range(n):
        a = terms[i][0]
        child = terms[i+1][0]
        u, v = terms[i+2]
        decl = prod('a', prod('dummy', 'r', ap(v, ap('marker', u))), 'e')
        expected = prod('k', decl, ap('k', fn([('dummy', 'r')], ap('marker', child))))
        got, count = p['head'](compile_term(a), 128)
        assert count > 0 and got == compile_term(expected)
    return n


def paired_test(n):
    src = Path(__file__).resolve().parents[1] / 'extra-argument' / 'literal' / 'probe.py'
    p = run_path(str(src))
    ap, fn, prod, call = (p[key] for key in ('app', 'bind', 'pi', 'call'))
    names = {'e': 'e', 'r': 'r'}

    def expand(t):
        if type(t) is str:
            return names[t]
        if type(t) is int:
            return t
        return node(t[0], expand(t[1]), expand(t[2]))

    def compile_normal(t):
        return norm(expand(p['compile_term'](t, ('marker',))))

    for name, expr in paired_definitions(p, True):
        names[name] = compile_normal(expr)
        assert scope(names[name]) == 0
        dtype((), names[name])
    inputs = p['xx'] + [('u', ap('sigmaDelta', 'x')), ('v', ap('sigmaDeltaP', 'x', 'xp', 'u')),
                        ('c', ap('E', 'x', 'xp')), ('cp', ap('Ep', 'x', 'xp', 'c'))]
    t, b = (call(k, 'u', 'v', 'c', 'cp') for k in ('c', 'cp'))
    raw_moves = attack(p, inputs, n)
    inner = prod('k', t, ap(b, 'k'))
    dom = prod('a', prod('dummy', 'r', inner), 'e')
    val = fn([('k', dom)], ap('k', fn([('dummy', 'r')], ap('marker', inner))))
    h0, k0 = fn(inputs, dom), fn(inputs, val)
    ctx = (node('pi', 'e', 0),)

    # Add one redex to each type body and to each consumer's binder,
    # leaving the protocol untouched. A development must remove them.
    def insert(t, consumer, depth=6):
        if not depth:
            identity = node('lam', 'e', 0)
            if consumer:
                assert tagged(t, 'lam')
                return node('lam', join(identity, t.a), t.b)
            return join(identity, t)
        assert tagged(t, 'lam')
        return node(t.op, t.a, insert(t.b, consumer, depth-1))

    previous = None
    different = 0
    for i in range(n):
        h1, k1 = p['plus'](h0), p['plus'](k0)
        args = list(map(compile_normal, [h0, k0, h1, k1, p['cpart'](i+1, False),
                                        p['cpart'](i+1, True), p['cpart'](i, True)]))
        h, k, hh, kk, c, d, old = args
        for term in args:
            dtype(ctx, term)
        a = join(h, names['Omega'], names['OmegaP'], hh, kk, c, d)
        g = join(old, names['Delta'], names['delta'], h, k, c, d)
        assert request(a, ctx) == 'e'
        gt = request(g, ctx)
        assert tagged(gt, 'pi') and gt.b == 'e'
        assert join(*map(norm, parts(gt.a))) == a
        da = join(insert(h, False), names['Omega'], names['OmegaP'],
                  insert(hh, False), insert(kk, True), c, d)
        dg = join(old, names['Delta'], names['delta'], insert(h, False),
                  insert(k, True), c, d)
        assert dev(da) == dev(a) and dev(dg) == dev(g)
        assert da != a and dg != g

        if previous:
            def compare(inner, depth):
                assert tagged(inner, 'pi') and inner.b.b == 0
                q = join(*map(norm, parts(inner.a)))
                for _ in range(4):
                    f, u, *args = parts(q)
                    assert tagged(f, 'lam')
                    q = join(change(f.b, u), *args)
                assert join(*map(norm, parts(q))) == change(a, depth, 0, True)
                assert join(*map(norm, parts(inner.b.a))) == change(g, depth+1, 0, True)
            ta, bg = map(lambda m: wh(dev(m)), previous)
            assert tagged(ta, 'pi') and ta.b == 'e'
            assert tagged(ta.a, 'pi') and ta.a.a == 'r'
            compare(ta.a.b, 1)
            assert tagged(bg, 'lam') and tagged(bg.a, 'pi') and bg.a.b == 'e'
            assert tagged(bg.a.a, 'pi') and bg.a.a.a == 'r'
            different += int(bg.a != ta)
            compare(bg.a.a.b, 1)
            assert tagged(bg.b, 'app') and bg.b.a == 0
            u = bg.b.b
            assert tagged(u, 'lam') and u.a == 'r' and u.b.a == 2
            compare(u.b.b, 2)
        previous = a, g
        h0, k0 = h1, k1
    return dict(raw_moves=raw_moves, stages=n, unequal_before_join=different,
                nodes=node.cache_info().currsize, inferences=infer.cache_info().currsize)


def run():
    lit = Literal(3, code(BASE))
    falsify(lit)
    counts = small(lit)
    shared_input(lit, 8)
    counts['shared_inputs'] = 8
    counts.update(paired_test(8))
    return counts


if __name__ == '__main__':
    print(json.dumps(run()))
