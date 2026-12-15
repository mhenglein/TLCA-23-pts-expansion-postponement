"""Trace where a forced product's return came from before substitution."""
from collections import Counter
from dataclasses import dataclass
from functools import cache
from itertools import product
import json
from pathlib import Path
from runpy import run_path

from audit import ref
from beta import inst, lift
from checker import Batch
from functions import spine
from loops import S as E, app, arr, lam, loop, pi, x, y, z, w
from transition import BASE, CTX, Q, R, code, demand

S = pi(E, arr(x, E))  # ΠA:e. A → e
END = lam(E, lam(x, pi(arr(y, E), app(x, y))))


def push(mode):
    # h, c:S, A:e, v:A, newest variable v. P = Πk:(A→e). k v.
    p = END[2][2]
    # h, c, A, v, k. P' reduces to P, never the reverse.
    delayed = pi(p[1], app(lam(E, lift(p[2])), E))
    b = delayed if mode == 'cast' else p
    if mode == 'direct':
        result = app(z, arr(R, p), lam(R, app(lift(w), lift(p))))
    else:
        # h, c, A, v, z':B. Send the whole argument to the next consumer.
        receive = lam(b, app(lift(z), arr(R, lift(b)), lam(R, y)))
        if mode in ('body', 'argument'):
            # Defer the marker behind g k or k (g e), with g supplied.
            body = mode == 'body'
            ty = arr(arr(y, E), E) if body else arr(E, y)
            value = lam(arr(y, E), app(x, y)) if body else lam(E, y)
            bg = pi(lift(p[1]), app(y, x) if body else app(x, app(y, E)))
            under_g = lam(bg, app(lift(w), arr(R, lift(bg)), lam(R, y)))
            receive = app(lam(ty, under_g), value)
        g = E if mode == 'bare' else arr(E, E)
        given = p if mode == 'bare' else lam(E, lift(p))
        t = x if mode == 'bare' else app(x, E)
        send = lam(g, lam(arr(t, E), app(x, app(lift(w, 2), lift(t)))))
        result = app(send, given, receive)
    return lam(S, lam(E, lam(x, result)))


def trial(modes, seed=E):
    # One free h. Use only one written occurrence of each operation.
    kinds = sorted(set(modes))
    term = END
    for mode in modes:
        term = app(('v', kinds.index(mode)), term)
    for mode in kinds:
        term = app(lam(arr(S, S), term), lift(push(mode), len(kinds)-kinds.index(mode)-1))
    return app(term, E, seed)


@dataclass(frozen=True, slots=True)
class Closure:
    term: tuple
    env: tuple = (0,)  # h at level 0
    address: str = ''

    def child(self, side, binding=None):
        env = self.env if binding is None else (binding,) + self.env
        return Closure(self.term[side], env, self.address + str(side))

    def height(self):
        return max((a.tick for a in self.env if isinstance(a, Binding)), default=0)


@dataclass(frozen=True, slots=True)
class Binding:
    value: Closure
    fn: Closure
    domain: Closure
    tick: int


def lookup(c):
    out = []
    while c.term[0] == 'v':
        a = c.env[c.term[1]]
        if isinstance(a, int):
            break
        out.append(a)
        c = a.value
    return c, out


def read(c, depth, k=0):
    op, a, *rest = c.term
    if op == 's' or (op == 'v' and a < k):
        return c.term
    if op == 'v':
        val = c.env[a-k]
        if isinstance(val, int):
            return ('v', depth+k-1-val)
        return lift(read(val.value, depth), k)
    return op, read(c.child(1), depth, k), read(c.child(2), depth, k+(op != '@'))


def expose(c, tick):
    stack = []
    for _ in range(5000):
        c = lookup(c)[0]
        if c.term[0] == '@':
            stack.append((c.child(2), c.child(1)))
            c = c.child(1)
        elif c.term[0] == 'lam' and stack:
            tick += 1
            value, fn = stack.pop()
            bind = Binding(value, fn, c.child(1), tick)
            c = c.child(2, bind)
        else:
            assert c.term[0] == 'pi' and not stack
            return c, tick
    raise AssertionError("head bound exceeded")


def open_shape(c):
    t = spine(c.term)
    if t[0] in ('lam', 'pi'):
        return t[0], -1, 0
    count = 0
    while t[0] == '@':
        count += 1
        t = t[1]
    assert t[0] == 'v'
    return 'v', t[1], count


def skip(c):
    # Follow paths exposing just a free variable before substitution.
    while True:
        tag, i, arity = open_shape(c)
        if tag == 'pi' or arity > 0:
            return c, tag == 'pi'
        assert tag == 'v'
        nxt = c.env[i].value
        assert nxt.height() < c.height()
        c = nxt


def trace(term, n, b=None, redirect=False):
    c, tick = Closure(term), 0
    visits, sites, counts = [], [], Counter()
    for j in range(n+1):
        depth = 2*j+1
        p, tick = expose(c, tick)
        if b:
            t = read(c, depth)
            actual = read(p, depth)
            assert actual == spine(t, ref['beta']) == spine(t, inst)
            # These examples do not depend on any of the retained k,d.
            v = ref['shift'](actual, 1-depth)
            assert lift(v, depth-1) == actual
            assert b.ep(CTX, v, Q).yes and b.ep(CTX, v, E).yes
            if redirect and demand(v) is None:
                counts['stop'] = j
                break
        if j == n:
            assert read(p.child(2, depth).child(2), depth+1)[0] != 'lam'
            break
        body = p.child(2, depth)
        assert body.term[0] == '@' and read(body.child(1), depth+1) == x
        lamd, _ = lookup(body.child(2))
        assert lamd.term[0] == 'lam' and read(lamd.child(1), depth+1) == R
        leaf, aliases = lookup(lamd.child(2, depth+1))
        assert leaf.term[0] == '@' and read(leaf.child(1), depth+2) == ('v', depth+1)
        sites.append(leaf.address)
        c, visible = skip(leaf.child(2))
        if not visible:
            assert aliases and open_shape(aliases[0].domain)[0] == 'pi'
            first = next(a for a in reversed(aliases) if open_shape(a.domain)[0] == 'pi')
            assert open_shape(first.fn)[0] == 'v'
            counts['hidden'] += 1
            if b:
                raw, receive = read(c, depth+2), read(first.domain, depth+2)
                p0 = spine(raw)
                if receive != p0:
                    # One body or argument step. A declaration can hide a
                    # move even when the first product on the real path cannot.
                    assert raw[0] == '@' and p0[2][1] == x
                    assert receive[1] == p0[1] and demand(receive, depth+1) is None
                    assert (demand(p0, depth+1) is None) == (j+1 == n)
                    src = first.domain.term[2]
                    if src == app(x, app(y, E)):
                        assert receive[2][1] == x and p0[2][2][0] in ('s', 'lam')
                        redex, target, label = receive[2][2], p0[2][2], 'argument'
                    else:
                        redex, target = receive[2], p0[2]
                        label = 'body' if src == app(y, x) else 'cast'
                        if label == 'cast':
                            assert spine(src) == app(x, y)
                    assert redex[1][0] == 'lam'
                    for beta in ref['beta'], inst:
                        assert beta(redex[1][2], redex[2]) == target
                    counts[label] += 1
                    counts['strict'] += 1
        else:
            counts['visible'] += 1
        if redirect and aliases:
            c, visible = aliases[0].domain, True
        visits.append((c.height(), c.address, visible))
    for i, (height, origin, visible) in enumerate(visits):
        if not visible:
            continue
        for later, address, _ in visits[i+1:]:
            if later < height:
                counts['older'] += 1
                break
            assert address != origin and address.startswith(origin)
            counts['inside'] += 1
    counts['origins'] += len(set(sites))
    return counts


def outer(term):
    # Supply both h and r via variables. The extra e binder permits
    # introducing the parameter of sort r using the rule (r,q,e).
    p = spine(term)
    # Inside λp:H.λl:r.λ_:e the parameter l is y, p is z.
    k = arr(arr(y, lift(p, 3)), E)
    body = pi(k, app(x, lam(z, app(lift(z, 2), lift(term, 5)))))
    return app(lam(CTX[0], lam(R, lam(E, body))), x, R, E)


class Rejected(Exception):
    pass


def paired_checker(p, body):
    """Sufficient R check, specializing to e and the (r,q,e) introduction."""
    values, types = {}, {}
    shift, subst = p['shift'], p['subst']

    @cache
    def weak(t):
        args = []
        for _ in range(256):
            if isinstance(t, str) and t in values:
                t = values[t]
            elif isinstance(t, tuple) and t[0] == 'app':
                args.append(t[2])
                t = t[1]
            elif isinstance(t, tuple) and t[0] == 'lam' and args:
                t = subst(t[2], 0, args.pop())
            else:
                return p['app'](t, *reversed(args))
        raise AssertionError("paired head budget exceeded")

    @cache
    def agree(t, u):
        if t == u:
            return True
        a, b = weak(t), weak(u)
        return a == b or (isinstance(a, tuple) and isinstance(b, tuple) and
                          a[0] == b[0] and agree(a[1], b[1]) and agree(a[2], b[2]))

    @cache
    def infer(ctx, t):
        if isinstance(t, int):
            return shift(ctx[t], t+1)
        if isinstance(t, str):
            return types[t] if t not in ('e', 'r') else t
        tag, a, b = t
        if tag == 'app':
            ty = weak(infer(ctx, a))
            if not isinstance(ty, tuple) or ty[0] != 'pi':
                raise Rejected("function has no product", a, ty)
            # Join only the two domains. Reduce both assignments to that
            # domain, leaving the codomain unchanged before substitution.
            other = infer(ctx, b)
            if not agree(ty[1], other):
                raise Rejected("incompatible domains", b, ty[1], other)
            return subst(ty[2], 0, b)
        s = weak(infer(ctx, a))
        if s not in ('e', 'r'):
            raise Rejected("unsorted domain", a, s)
        ext = (a,) + ctx
        out = infer(ext, b)
        if tag == 'lam':
            intro = ('pi', a, out)
            infer(ctx, intro)
            return intro
        assert tag == 'pi'
        if weak(out) != 'e':
            raise Rejected("unsorted codomain", b, out)
        # For r we need q instead of e. Only (e,e,e) also admits (e,e,q).
        if s == 'r' and not (isinstance(b, tuple) and b[0] == 'pi' and
                             weak(infer(ext, b[1])) == 'e'):
            raise Rejected("no product at q", b)
        return 'e'

    # All names expand to closed terms using only earlier definitions.
    for name, expr in paired_definitions(p, body):
        assert name not in values and name not in ('e', 'r')
        v = p['compile_term'](expr, ())
        types[name] = infer((), v)
        values[name] = v
    marker = ('pi', 'e', 0)
    assert infer((), marker) == 'e'

    def both(term):
        # A product formed at e with e domain also has sort q.
        assert term[0] == 'pi' and infer((marker,), term) == 'e'
        assert weak(infer((marker,), term[1])) == 'e'

    return both


def paired_definitions(p, body):
    """Closed abbreviations for every symbol in the raw paired probe."""
    ap, fn, prod, xx, pb = (p[key] for key in ('app', 'bind', 'pi', 'xx', 'pb'))

    def telescope(binders, term):
        for name, ty in reversed(binders):
            term = prod(name, ty, term)
        return term

    def arrow(a, b='e'):
        return prod('_', a, b)

    def predicates(a, b):
        l = prod('x', a, arrow(ap(b, 'x')))
        m = prod('x', a, prod('xp', ap(b, 'x'), arrow(ap('p', 'x', 'xp'))))
        return [('p', l), ('b', m)]

    def fam(a, b):
        (i, l), (_, m) = predicates(a, b)
        return prod(i, l, arrow(m)), telescope(predicates(a, b), arrow(ap('t', 'p', 'b')))

    f, fp = fam('X', 'Xp')
    args = [('X', 'e'), ('Xp', arrow('X')), ('f', arrow(f, 'X')),
            ('fp', prod('t', f, arrow(fp, ap('Xp', ap('f', 't')))))]
    prefix = [name for name, _ in args]
    at = ap('x', *prefix)
    yield 'U', telescope(args, f)
    yield 'Up', fn([('x', 'U')], telescope(args,
        telescope(predicates('X', 'Xp'), arrow(ap(at, 'p', 'b')))))

    def pull(w):
        return fn(xx, ap(w, ap('f', at), ap('fp', at, ap('xp', *prefix))))

    f, fp = fam('U', 'Up')
    for name, var in [('tau', 't'), ('tauP', 'tp')]:
        outer = [('t', f)] + ([('tp', fp)] if var == 'tp' else [])
        yield name, fn(outer + args + predicates('X', 'Xp'), ap(var, pull('p'), pull('b')))

    def sigma(x):
        return ap(x, 'U', 'Up', 'tau', 'tauP')

    yield 'd', fn(xx[:1], ap('tau', sigma('x')))
    yield 'dp', fn(xx, ap('tauP', sigma('x'), sigma('xp')))
    (_, l), (_, m) = predicates('U', 'Up')
    yield 'L', l
    yield 'M', fn(pb[:1], m)
    uv = [('u', ap(sigma('x'), 'p', 'b')), ('v', ap(sigma('xp'), 'p', 'b', 'u'))]
    yield 'J', fn(pb, telescope(xx + uv, ap('p', 'x', 'xp')))
    yield 'Jp', fn(pb + [('h', ap('J', 'p', 'b'))], telescope(xx + uv,
                    ap('b', 'x', 'xp', ap('h', 'x', 'xp', 'u', 'v'))))
    yield 'Omega', ap('tau', 'J')
    yield 'OmegaP', ap('tauP', 'J', 'Jp')
    shifted = [ap('d', 'x'), ap('dp', 'x', 'xp')]
    yield 'E', fn(xx, telescope(pb + uv, ap('p', *shifted)))
    cs = [('c', ap('E', 'x', 'xp')), ('cp', ap('Ep', 'x', 'xp', 'c'))]
    yield 'Ep', fn(xx + cs[:1], telescope(pb + uv,
                   ap('b', *shifted, ap('c', 'p', 'b', 'u', 'v'))))
    yield 'Delta', fn(xx, telescope(cs, 'e'))
    value = ap('a', 'c', 'cp')
    yield 'delta', fn(xx + [('a', ap('Delta', 'x', 'xp'))],
                      telescope(cs, arrow(value) if body else value))
    yield 'sigmaDelta', fn(xx[:1], ap(sigma('x'), 'Delta', 'delta'))
    yield 'sigmaDeltaP', fn(xx + [('u', ap('sigmaDelta', 'x'))],
                            ap(sigma('xp'), 'Delta', 'delta', 'u'))


def paired_controls(stages=10, typed=3):
    # Raw evaluation leaves the names opaque. Typing checks their definitions.
    assert 1 <= typed <= stages
    src = Path(__file__).resolve().parents[1] / 'extra-argument' / 'literal' / 'probe.py'
    p = run_path(str(src))
    ap, fn, prod, call = (p[key] for key in ('app', 'bind', 'pi', 'call'))
    inputs = p['xx'] + [('u', ap('sigmaDelta', 'x')), ('v', ap('sigmaDeltaP', 'x', 'xp', 'u')),
                        ('c', ap('E', 'x', 'xp')), ('cp', ap('Ep', 'x', 'xp', 'c'))]
    t, b = (call(n, 'u', 'v', 'c', 'cp') for n in ('c', 'cp'))

    def encode(term):
        if term[0] == 's':
            return {E: 'e', R: 'r'}[term]
        if term[0] == 'v':
            return term[1]
        op = 'app' if term[0] == '@' else term[0]
        return op, encode(term[1]), encode(term[2])

    def compiled(t):
        return p['compile_term'](t, ('marker',))

    def raw(t):
        if isinstance(t, str):
            return ('s', t)
        if isinstance(t, int):
            return ('v', t)
        return ('@' if t[0] == 'app' else t[0]), raw(t[1]), raw(t[2])

    def expose_raw(t):
        result, count = p['head'](t, 64)
        assert result is not None and spine(raw(t), inst) == raw(result)
        return result, count

    # Check the open handlers separately. Context h, T:e, B:T→e or h, T:e, v:T.
    batch = Batch(3, [code(BASE)], cap=5, queries=80000)
    both = {body: paired_checker(p, body) for body in (True, False)}
    for body in (True, False):
        def point(t, b):
            if body:
                return prod('k', t, ap(b, 'k'))
            return prod('k', prod('a', t, 'e'), ap('k', b))

        def outputs(t, b):
            nxt = point(t, b)
            # 'd' is an opaque constant used by plus, never bind it.
            dom = prod('dummy', 'r', nxt)
            val = fn([('dummy', 'r')], ap('marker', nxt))
            if body:
                dom = prod('a', dom, 'e')
                val = fn([('k', dom)], ap('k', val))
            return nxt, dom, val

        ctx = (arr(x, E) if body else x, E) + CTX
        n = pi(y if body else arr(y, E), app(y, x) if body else app(x, y))
        a, v = arr(R, n), lam(R, app(w, lift(n)))
        if body:
            a = arr(a, E)
            v = lam(a, app(x, lift(v)))
        for term, target in ((n, Q), (n, E), (a, E), (v, arr(a, E) if body else a)):
            assert batch.ep(ctx, term, target).yes
            assert batch.infer(ctx, term).types.get(target) == batch.all

        # Compare both encodings before inserting the recursive calls.
        for term, template in zip((n, a, v), outputs('T', 'B'), strict=True):
            assert encode(term) == p['compile_term'](template, ('B', 'T', 'marker'))
        _, dom, val = outputs(t, b)
        left, right = fn(inputs, dom), fn(inputs, val)

        def stage(i, second):
            return call(p['cpart'](i, second), left, right,
                        p['cpart'](i, False), p['cpart'](i, True))

        for i in range(stages):
            u, v = (stage(i, second) for second in (False, True))
            left, right = p['plus'](left), p['plus'](right)
            un, vn = (stage(i+1, second) for second in (False, True))
            q = compiled(point(u, v))
            if i == 0:
                # Identical raw term, but link it against the other delta.
                try:
                    both[not body](q)
                except Rejected as ex:
                    expected = 'function has no product' if body else 'incompatible domains'
                    assert ex.args[0] == expected
                else:
                    raise AssertionError("swapped delta accepted")
            later = compiled(point(un, vn))
            assert p['head'](q, 64) == (q, 0)
            expected = ap(0, ('lam', 'r', ap(2, p['shift'](later, 2))))
            if body:
                assert q[2][1] != 0
                actual, count = expose_raw(q[2])
            else:
                assert q[2][1] == 0 and q[2][2][0] == 'app'
                value, count = expose_raw(q[2][2])
                actual = ap(0, value)
            assert count > 0 and actual == expected
            if i < typed:
                both[body](q)
                both[body](('pi', q[1], actual))
            ty = ('pi', 'r', p['shift'](later, 1))
            assert expose_raw(compiled(u))[0] == (('pi', ty, 'e') if body else ty)
    return {'paired_internal': 2*stages, 'paired_products_typed': 4*typed, 'swapped_delta': 2}


def wrong_cut():
    # An untypable raw loop. Exposing one more product *inside* h Z
    # would make the same test reject a genuine infinite literal path.
    f = lam(E, pi(E, app(x, lam(R, app(w, app(z, z))))))
    t = app(f, f)
    p = spine(t)
    assert p == spine(t, inst)
    assert demand(t) == lift(t, 2) == demand(p)
    advanced = pi(E, app(x, lam(R, app(z, lift(p, 2)))))
    assert advanced in ref['steps'](p)
    assert demand(advanced) == lift(p, 2)
    assert Batch(3, [code(BASE)]).ep(CTX, t, E).no


def run():
    stats = Counter()
    kinds = ('direct', 'bare', 'hidden', 'cast')
    b = Batch(3, [code(BASE)], cap=5, queries=80000)
    for n in range(1, 5):
        for modes in product(kinds, repeat=n):
            b.clear()
            t = trial(modes)
            assert b.ep(CTX, t, E).yes
            row = trace(t, n, b)
            assert row['hidden'] == modes.count('cast') + modes.count('hidden')
            assert row['strict'] == modes.count('cast')
            assert row['origins'] == len(set(modes))
            altered = trace(t, n, b, redirect=True)
            end = modes.index('cast')+1 if 'cast' in modes else n
            assert altered['stop'] == end
            stats['early'] += int(end < n)
            stats.update(row)
            stats['runs'] += 1
    for n in range(1, 4):
        for modes in product(('cast', 'body', 'argument'), repeat=n):
            b.clear()
            t = trial(modes)
            assert b.ep(CTX, t, E).yes
            row = trace(t, n, b)
            assert row['strict'] == n and trace(t, n, b, redirect=True)['stop'] == 1
            for label in ('cast', 'body', 'argument'):
                assert row[label] == modes.count(label)
                stats['inner_' + label] += row[label]
            stats['inner_runs'] += 1
    # One receiver has a product where the original argument had an application.
    for modes in [('hidden',)*6, ('hidden', 'bare', 'hidden')]:
        b.clear()
        t = trial(modes)
        assert b.ep(CTX, t, E).yes
        trace(t, len(modes), b)
        trace(t, len(modes), b, redirect=True)
        stats['redirects'] += modes.count('hidden')
    # A pre-existing product can also lead to a *newer* environment.
    for modes in [('direct',), ('hidden', 'direct'), ('cast', 'bare', 'hidden')]:
        high = Batch(3, [code(BASE)], cap=64, queries=120000)
        t = outer(trial(modes))
        assert high.ep(CTX, t, E).yes
        row = trace(t, len(modes)+1, high)
        assert row['inside'] == len(modes)
        stats['inside'] += row['inside']
    for mode in kinds:
        # Untyped trace count only. Do not expand the entire exponential term.
        row = trace(trial([mode]*200), 200)
        assert row['origins'] == 1
        stats['long_moves'] += row['hidden'] + row['visible']
        # A genuine divergent seed, replayed through the first state.
        b.clear()
        t = trial([mode], seed=loop(x))
        assert b.ep(CTX, t, E).yes
        trace(t, 1, b)
        stats['divergent_seeds'] += 1
    stats.update(paired_controls())
    wrong_cut()
    return dict(stats)


if __name__ == '__main__':
    print(json.dumps(run(), sort_keys=True))
