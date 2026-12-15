"""Search for a repeating type in an alternating call. See notes/route-a-seed.md."""
from collections import Counter
from itertools import product

import beta
from audit import Literal, ref
from beta import head, head_step, inst, joins, lift
from checker import Batch, Decision
from loops import S, app, arr, lam, loop, pi, x, y, z
from overlap import inline, key, normal, replay
from retention import CTX, G, H, call, chain, g, h, refhead, slot
from tables import Pattern, Sparse, images


def neg(a):
    return arr(a, S)


def frame(a):
    return arr(a, neg(neg(a)))


def iterate(a, n):
    for _ in range(n):
        a = frame(a)
    return a


# G = Pi X:*. (* -> X) -> *. Erase the callback only in types.
def observer(body):
    return lam(S, lam(arr(S, x), lift(body)))


probe = observer(frame(x))
blind = observer(x)


def apply_g(t, fun=probe):
    return inst(t, fun)


def contraction(t):
    new = head_step(t)
    assert new is not None and new == head_step(t, ref['beta'])
    return new


def actuals(t, u):
    """Use h u for the receiver, then * for the fresh dummy."""
    p = head(t)
    assert refhead(t) == p and p[0] == 'pi' and joins(p[1], u)
    result = inst(p[2], app(h, u))
    assert result == ref['beta'](p[2], app(h, u))
    arg = slot(p[2])
    if arg is None:
        return result, None
    assert p[2][1][1] == lift(g) and p[2][2][1] == S
    assert arg[:2] == ('@', lift(h, 2))
    new = inst(inst(arg[2], S), app(h, u))
    assert new == ref['beta'](ref['beta'](arg[2], S), app(h, u))
    body = inst(result[2][2], S)
    assert body == call(u, new)
    return result, new


def run(t, u, n):
    types = []
    for i in range(n + 1):
        b, arg = actuals(t, u)
        if types:
            assert joins(types[-1][1][2], b)
        types.append(b)
        if i == n:
            assert arg is None
        else:
            assert arg is not None
            t, u = u, arg
    return types


def encode(a, n):
    # (a -> *) -> F^n a
    assert n > 0
    t = lam(neg(a), lam(lift(a), lam(neg(lift(a, 2)), app(z, y))))
    for i in range(1, n):
        b = iterate(a, i)
        inner = app(lift(t, 3), z)
        t = lam(neg(a), lam(lift(b), lam(neg(lift(b, 2)), app(x, inner))))
    return t


def decode(a, n):
    # F^n a -> a -> *. Supply an inhabitant of F^i a for each i > 0.
    assert n > 0
    t = lam(frame(a), lam(lift(a), app(y, x, lam(lift(a, 2), S))))
    for i in range(1, n):
        b = iterate(a, i - 1)
        default = lam(b, lam(neg(lift(b)), app(x, y)))
        cont = lam(lift(frame(b), 2), app(lift(t, 3), x, y))
        t = lam(iterate(a, i+1), lam(lift(a), app(y, lift(default, 2), cont)))
    return t


def check_codes():
    batch = Batch(1, [3], cap=5, queries=60000)
    literal = Literal(1, 3)
    stats = Counter()
    for n in range(1, 10):
        enc, dec = encode(x, n), decode(x, n)
        ty = iterate(x, n)
        for fn, target in [(enc, arr(neg(x), ty)), (dec, arr(ty, neg(x)))]:
            assert batch.ep((S,), fn, target) == Decision(1, 0, 0)
            stats['R functions'] += 1
            if n <= 4:
                assert literal.ep((S,), fn, target)
                stats['literal'] += 1
        # Context X:*, f:X->*, a:X. Both substitution implementations.
        p = app(lift(dec, 2), app(lift(enc, 2), y), x)
        assert batch.ep((y, neg(x), S), p, S).yes
        for _ in range(100):
            if p == app(y, x):
                break
            p = contraction(p)
            stats['contractions'] += 1
        assert p == app(y, x)
        # The two type shapes are not definitionally equal on a free X.
        assert not joins(ty, x)
    print('Retractions:', dict(stats), 'queries', len(batch.memo))


def diagonal():
    # X, s:F^n X -> X, r:X -> F^n X, phi:* -> *. No equation for s,r.
    # Check H ->* v (r (s I(v))). The missing equation is used only after this.
    batch = Batch(1, [3], cap=5, queries=60000)
    for n in range(1, 6):
        a = iterate(x, n)
        ctx = (neg(S), lift(arr(x, a)), arr(a, x), S)
        e, p = lift(encode(x, n), 3), lift(decode(x, n), 3)
        v = lam(lift(a, 3), app(y, app(lift(p), x, app(lift(z), x))))
        image = app(e, lam(lift(x, 3), app(lift(v), app(lift(y), x))))
        term = app(p, image, app(z, image))
        assert batch.ep(ctx, term, S).yes
        want = app(v, app(y, app(z, image)))
        for _ in range(100):
            if term == want:
                break
            term = contraction(term)
        assert term == want
        # A neutral f and its eta expansion have different beta normal forms.
        eta = lam(y, app(lift(decode(x, n), 2),
                         app(lift(encode(x, n), 2), y), x))
        assert normal(eta) == lam(y, app(y, x)) != x
    print('Diagonal to r(s a): 5 lengths, no eta used')


def pairs(n, base):
    """X0=*, B0=base. Return X_{n+1},X_n, B_i(h X_i) in visit order."""
    t, b = S, lift(base)
    out = [base]
    for _ in range(n):
        a = app(h, t)
        t = pi(t, b)
        b = app(lift(g), lift(out[-1]), lam(S, app(y, lift(a, 2))))
        out.append(inst(b, app(h, t)))
    return pi(t, b), t, out[::-1]


def goal(t, u, result):
    return CTX, lam(S, lift(call(t, u))), arr(S, result)


def table_controls():
    batch = Batch(2, range(4096), cap=8, queries=60000)
    base = batch.mask[0, 0] & batch.mask[0, 0, 0]
    cases = []
    for n, tail in [(1, S), (2, S), (2, inline(frame(x), 0))]:
        t, u, results = pairs(n, tail)
        assert run(t, u, n) == results
        query = goal(t, u, results[0])
        dec = batch.ep(*query)
        assert base & dec.yes == base
        if tail != S:
            assert dec.yes == ordinary_filter(batch, tail)
            print('Raw unknowns on loop test:', dec.unknown.bit_count())
        else:
            assert not dec.unknown
        cases.append(dec.yes.bit_count())
        if n == 1:
            for code in range(4096):
                literal = Literal(2, code)
                assert literal.ep(*query) == bool(dec.yes >> code & 1)
                literal.types.cache_clear()
    print('R/EP across 4096 tables:', cases)


def prefixes():
    batch = Batch(1, [3], cap=16, queries=60000)
    assert batch.ep((), probe, G).yes and batch.ep((), blind, G).yes
    assert batch.ep((), loop(x, result=H), H).yes
    stats = Counter()
    for n in range(1, 5):
        for word in product(('static', 'delayed', 'whole', 'head'), repeat=n):
            t, u = chain(word)
            types = run(t, u, n)
            batch.clear()
            query = goal(t, u, types[0])
            assert batch.ep(*query).yes
            stats['typed pairs'] += 1
            if n <= 2:
                assert Literal(1, 3).ep(*query)
                stats['literal'] += 1
            for i, b in enumerate(types):
                a = apply_g(b)
                assert normal(a) == replay(a) == iterate(S, n - i)
                assert normal(apply_g(b, blind)) == S
                stats['types'] += 1
                if i:
                    stats['blind repeats'] += i
    print('Finite tests:', dict(stats))


def dependence():
    # Z = (λ_:V.(λ_:*. *) d) a uses both local binders under Πa and λd.
    v = neg(S)
    z0 = app(lam(v, app(lam(S, S), y)), y)
    t = pi(v, app(lift(g), S, lam(S, app(y, app(lift(h, 2), z0)))))
    bs = run(t, v, 1)
    assert actuals(t, v)[1] == app(lam(v, app(lam(S, S), S)), app(h, v))
    assert bs[1] == S and normal(apply_g(bs[0])) == frame(S)
    assert Literal(1, 3).ep(*goal(t, v, bs[0]))
    print('Retained variables: both substitutions replayed')


def open_operators():
    # Keep Z as a variable of the right type. Never assume an unfolding.
    p = pi(S, arr(arr(x, x), x))
    ctx = CTX + (p,)
    batch = Batch(1, [3], cap=10, queries=60000)
    for n in range(1, 5):
        # Build with L as the oldest free name, abstract it over the result.
        b = pairs(n, z)[-1][0]
        fn = lam(S, swap(b))
        assert batch.ep(CTX, fn, neg(S)).yes
        base = app(z, S, fn)
        t, u, bs = pairs(n, base)
        assert bs[0] == contraction(app(fn, base))
        assert run(t, u, n) == bs and bs[-1] == base
        _, subject, target = goal(t, u, bs[0])
        assert batch.ep(ctx, subject, target).yes
        # No fixed-point equation for a free variable Z.
        assert not joins(bs[0], bs[-1])
    print('Open operators: 4 typed tests, all stopped, no Z equation assumed')


def swap(t, d=0):
    """Reorder free names [g,h,L] to [L,g,h], nearest first."""
    if t[0] == 'v' and t[1] >= d:
        return 'v', d + (1, 2, 0)[t[1]-d]
    if len(t) == 2:
        return t
    return t[0], swap(t[1], d), swap(t[2], d + (t[0] != '@'))


def ordinary_filter(batch, w):
    # See route-a-tables. W is an application with assignment ending at 0.
    pat = Pattern(2)
    pat.query((), w, 0)
    pat.compact()
    assert Sparse(pat).ep((), w, S).yes
    w0 = images(pat, batch)
    # The direct checker can find W:0 separately from the failing larger search.
    assert batch.ep((), w, S).yes == w0
    valid, unk = batch.valid(CTX)
    assert not unk
    # h 0 forces 0:0. h X1 forces X1=(0 -> W) to have sort 0.
    out = w0 & valid & batch.mask[0, 0]
    x1 = (batch.mask[0, 0] & batch.mask[0, 0, 0] |
          batch.mask[0, 1] & batch.mask[1, 0, 0])
    print('D filters W, context with 0:0, X1:', w0.bit_count(),
          out.bit_count(), (out & x1).bit_count())
    return out & x1


def same_view(t, height):
    """Check all F layers, retaining the last active endpoint."""
    for _ in range(height):
        u = head(t)
        assert u[0] == 'pi' and u == frame(u[1])
        t = u[1]
    return t


def challenge():
    batch = Batch(1, [3], cap=16, queries=60000)
    tmpl = frame(x)
    # A raw solution of L = F L. The self-call x x cannot type.
    q = lam(S, frame(app(x, x)))
    bad = app(q, q)
    assert contraction(bad) == frame(bad)
    assert not Literal(1, 3).types((), bad)
    t, u, bs = pairs(1, bad)
    assert run(t, u, 1) == bs
    assert contraction(contraction(apply_g(bs[0]))) == frame(bad)
    assert not batch.ep(*goal(t, u, bs[0])).yes

    # Type code that exposes the same shape forever, with distinct suspensions.
    tail = inline(tmpl, 0)
    keys = set()
    for i in range(8):
        w = inline(tmpl, i)
        u = w
        for _ in range(5+2*i):
            u = contraction(u)
        assert u == frame(inline(tmpl, i+1))
        mark = key(w)[1]
        assert mark == replay(w[2]) and mark not in keys
        keys.add(mark)

    t, u, bs = pairs(4, tail)
    assert run(t, u, 4) == bs and batch.ep(*goal(t, u, bs[0])).yes
    stats = Counter()
    for i, b in enumerate(bs):
        # The weak head exposes F once. No need to normalize the tail.
        a = apply_g(b)
        for nxt in bs[i+1:]:
            a = contraction(contraction(a))
            assert a == frame(apply_g(nxt))
            a = a[1]
        assert a == tail
    for height in (4, 6, 7):
        stops = [same_view(apply_g(b), height) for b in bs]
        assert stops == [inline(tmpl, height-4+i) for i in range(5)]
        assert len({key(w)[1] for w in stops}) == 5
        stats['apparent repeats'] += len(stops)*(len(stops)-1)//2
    # At any common stage j the open finite expressions end at one shared X.
    # Closure under all larger cuts follows by uniform insertion of F.
    for j in (0, 2, 7):
        cut = [iterate(x, 4-i+j) for i in range(5)]
        assert all(not any(ref['steps'](c)) for c in cut)
        assert len(set(cut)) == 5
        stats['distinct cut pairs'] += 10
    print('Raw cycle rejected. Eight different suspensions.', dict(stats))


if __name__ == '__main__':
    beta.MAX_NODES = 500000
    dependence()
    prefixes()
    challenge()
    table_controls()
    check_codes()
    diagonal()
    open_operators()
