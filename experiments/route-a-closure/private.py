"""Test whether a caller using the actual recursive type can force loss."""
from collections import Counter
from functools import cache
import json
from pathlib import Path
from runpy import run_path

from audit import Literal, ref
from beta import inst, lift
from challenge import raw
from functions import develop
from loops import S as E, app, arr, lam, pi, x, y, z
from specialize import paired_definitions
from supply import change, dtype, infer, join, node, norm, parts, request, scope, tagged, wh
from transition import BASE, CTX, Q, R, code


# Compare raw steps with the symbolic description in two different contexts.
# First replace b with λk:T.k z, where z is free. Then supply z itself.
end = arr(E, E)
tail = arr(R, end)
last = arr(tail, E)
op = lam(last, app(x, lam(R, app(z, end))))
n = pi(last, app(lift(op), x))
a = arr(R, n)
t = arr(a, E)
carrier = lam(lift(t), app(x, y))     # Γ,z:a
marker = lam(R, app(y, lift(n)))       # Γ
contexts = ((arr(t, E),) + CTX, (a,) + CTX, CTX)
close = ref['closure']
images_at = [close(f) for f in (carrier, marker)]


@cache
def images(m, mode, depth=0):
    op, k, *rest = m
    j = ('v', depth)
    if m == j:
        return {lift(f, depth) for f in images_at[mode]}
    if op == 'v':
        return {('v', k - (k > depth and mode == 1))}
    if op == 's':
        return {m}
    u, = rest
    vals = images(u, mode, depth + (op != '@'))
    out = {(op, f, v) for f in images(k, mode, depth) for v in vals}
    if op == '@' and k == j:
        if mode == 0:
            out.update(app(v, j) for v in vals)
            if u[0] == 'lam':
                out.update(inst(v[2], j) for v in vals)
        else:
            out.update(lift(inst(f[2], R), depth) for f in images_at[mode])
    return out


def clients():
    # m = b (λp:a.body) where body may itself use b, p or h.
    for size in (1, 3, 5):
        for body in raw(size, 3):
            yield app(x, lam(lift(a), body))
    # p r has the dependent type N. Apply it and ask for a sorted return
    # under a lambda, including cases that require q.
    for body in (E, end, pi(E, end), app(lam(E, x), end)):
        c = lam(tail, body)
        got = app(x, R, c)
        yield app(x, lam(lift(a), got))
        for domain in (R, E):
            use = lam(domain, lift(got))
            accept = arr(arr(domain, body), E)
            yield app(x, lam(lift(a), pi(accept, app(x, lift(use)))))
    # An exposed call comes from inside a consumed lambda.
    c = app(z, lift(t, 2))
    yield app(x, lam(lift(a), app(y, c)))
    # Erase an expanded annotation. A pass before the erasure can only
    # treat this binder structurally. Also use it inside the second call.
    expanded = app(lam(E, lift(a, 2)), E)
    assert expanded not in close(lift(a)) and lift(a) in close(expanded)
    for ann in (lift(a), expanded):
        inner = app(x, lam(ann, app(x, R, lam(tail, E))))
        yield inner
        yield app(x, lam(ann, lift(inner)))
        use = app(x, R, lam(tail, E))
        body = pi(use, app(z, lam(lift(ann, 2), lift(use, 2))))
        yield app(x, lam(ann, body))
        yield app(lam(lift(a), app(y, lam(lift(ann), app(y, R, lam(tail, E))))),
                  lift(marker))
    const = lam(lift(a), E)
    for v in (app(x, const), app(lam(lift(arr(t, E)), app(x, lift(const))), x)):
        yield v
        yield app(lam(E, arr(x, x)), v)
        yield app(x, lam(lift(a), lift(v)))
        yield pi(v, app(y, lift(const)))


def at_returns(lit):
    # The application initially has assignment P. Its two reducts carry Q.
    # Test the change in both directions, also under r which demands sort q.
    returns = misses = 0
    for p in close(n):
        for q in close(n):
            fun = lam(arr(R, p), app(x, R))
            arg = lam(R, app(y, lift(q)))
            original = app(fun, arg)
            contractum = app(arg, R)
            final = app(x, q)
            assert p in lit.types(CTX, original)
            assert contractum in set(ref['steps'](original))
            assert final in set(ref['steps'](contractum))
            assert q in lit.types(CTX, contractum) and q in lit.types(CTX, final)
            misses += int(p not in lit.types(CTX, final))
            for reply in (original, contractum, final):
                use = lam(R, lift(reply))
                k = arr(arr(R, n), E)
                subject = pi(k, app(x, lift(use)))
                assert {E, Q} <= lit.types(CTX, subject)
            returns += 1
    assert misses > 0
    return returns, misses


def finite():
    lit = Literal(3, code(BASE))
    for ctx in contexts:
        for i, entry in enumerate(ctx):
            assert lit.sorted(ctx[i+1:], entry)
    assert {E, Q} <= lit.types(CTX, n) and lit.ep(CTX, marker, a)
    assert lit.ep(contexts[1], carrier, lift(arr(t, E)))
    # A D and R typed lambda argument defeats the old development law.
    f = lam(lift(a), E)
    source = app(x, f)
    target = app(f, x)
    assert lit.ep(contexts[0], source, E) and lit.ep(contexts[1], target, E)
    assert develop(target) == E
    assert app(develop(source)[2], x) not in close(develop(target))
    assert E in images(develop(source), 0)
    # Conversion alone at the destination fails to restore q.
    hidden = app(lam(E, lift(n)), E)
    assert n in close(hidden) and E in lit.types(CTX, hidden)
    assert Q not in lit.types(CTX, hidden) and not lit.sorted(CTX, arr(R, hidden))

    stats = Counter()
    stats['returns'], stats['lost_exact_assignment'] = at_returns(lit)
    for m in set(clients()):
        stats['raw'] += 1
        if E not in lit.types(contexts[0], m):
            continue
        stats['typed'] += 1
        for mode, value in enumerate((carrier, marker)):
            opened = m
            # The first step keeps a fresh z in place of b.
            m = inst(lift(m, 1, 1), value) if not mode else inst(m, value)
            pool = set()
            for u in close(opened):
                pool.update(images(u, mode))
            actual = close(m)
            assert actual <= pool
            stats['caller' if not mode else 'marker'] += len(actual)
            for v in actual:
                assert lit.ep(contexts[mode+1], v, E)
                stats['checked'] += 1
    return dict(stats)


def reconstructed(limit):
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
    inner = prod('k', t, ap(b, 'k'))
    dom = prod('a', prod('dummy', 'r', inner), 'e')
    val = fn([('k', dom)], ap('k', fn([('dummy', 'r')], ap('marker', inner))))
    h0, k0 = fn(inputs, dom), fn(inputs, val)
    ctx = (node('pi', 'e', 0),)

    previous = None
    for i in range(limit+1):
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

        partial = norm(join(h, names['Omega'], names['OmegaP'], hh, kk))
        ty = dtype(ctx, partial)
        assert ty == node('pi', partial.a, node('pi', partial.b.a, 'e'))
        assert not any(map(scope, [c, d, ty]))
        # Add g : Πf:(Πc d.e). f c_i d_i. No occurrence of T_i in g or P.
        decl = node('pi', ty, join(0, c, d))
        assert dtype(ctx, decl) == 'e'
        private = join(0, change(partial, 1, 0, True))
        got = request(private, (decl,) + ctx)
        assert got == change(wh(join(partial, c, d)), 1, 0, True)
        if previous:
            typ, oper, split, client = previous

            def compare(product, depth):
                assert tagged(product, 'pi') and product.b.b == 0
                pre = join(*map(norm, parts(product.a)))
                for _ in range(4):
                    v, u, *args = parts(pre)
                    assert tagged(v, 'lam')
                    pre = join(change(v.b, u), *args)
                assert join(*map(norm, parts(pre))) == change(a, depth, 0, True)
                assert join(*map(norm, parts(product.b.a))) == change(g, depth+1, 0, True)

            def check_ty(form, depth):
                assert tagged(form, 'pi') and form.b == 'e'
                assert tagged(form.a, 'pi') and form.a.a == 'r'
                compare(form.a.b, depth+1)

            check_ty(wh(typ), 0)
            check_ty(split, 1)
            body = wh(oper)
            assert tagged(body, 'lam')
            check_ty(body.a, 0)
            assert tagged(body.b, 'app') and body.b.a == 0
            wrapped = body.b.b
            assert tagged(wrapped, 'lam') and wrapped.a == 'r' and wrapped.b.a == 2
            compare(wrapped.b.b, 2)

            # With g newest, instantiate the common N. Replay the two
            # contractions with the literal caller λu:D(U). (g P) u.
            def up(term):
                return change(term, 1, 0, True)

            common = up(node('pi', a, join(up(g), 0)))
            domain = node('pi', 'r', up(common))
            value = node('lam', 'r', join(2, up(common)))
            operation = node('lam', node('pi', domain, 'e'), join(0, up(value)))
            arg = node('lam', domain, join(up(client), 0))
            assert wh(join(operation, arg)) == join(client, value)
        previous = a, g, got, private
        h0, k0 = h1, k1
    return dict(private=limit, nodes=node.cache_info().currsize,
                inferences=infer.cache_info().currsize)


if __name__ == '__main__':
    print(json.dumps({**finite(), **reconstructed(6)}, sort_keys=True))
