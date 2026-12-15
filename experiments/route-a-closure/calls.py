"""A changed function declaration and a delayed substitution. See route-a-calls.md."""
from collections import Counter
import json

from audit import Literal, ref
from beta import head_step, inst, lift, steps
from challenge import raw
from checker import Batch, check_term, support
from dependency import D, I, J, Y, programs
from loops import S, app, arr, lam, loop, pi, x, y, z

ONE = ('s', 1)
X = arr(Y, arr(S, D))
X0 = arr(Y, arr(S, Y))
a = lam(Y, lam(S, y))
j = app(lam(X, x), a)
P = arr(X0, S)


def decl(u):
    return pi(P, app(x, u))


def plug(t, u):
    r = inst(t, u)
    assert ref['beta'](t, u) == r
    return r


def follow(u, n):
    for _ in range(n):
        r = head_step(u)
        assert r is not None and r == head_step(u, ref['beta'])
        u = r
    return u


def setup(b):
    """b in Γ,y:D. F in Γ,y:D. Both returns in Γ,s:Y. M,T under s,g."""
    B = arr(b, S)

    def at(n, u):
        return plug(lift(B, n, 1), u)

    # Under y,v replace B's y by v (v y e) B(y).
    w = app(x, app(x, y, S), lift(B))
    f = lam(X, at(2, w))
    # Change y to the newest s. The numeral for the free name stays the same.
    fs = plug(lift(f, 1, 1), x)
    assert fs == f
    # Under s,g,d,y the name g is at index 2.
    m = lam(S, app(lam(D, app(z, lift(f, 3, 1))), z))
    old = at(1, app(j, x, S))
    assert at(1, x) == B and follow(app(j, x, S), 3) == x
    # Short joins by reducing only the projection inside each copy of B.
    for c, dst in ((a, B), (j, old)):
        u = app(c, app(c, x, S), B)
        assert follow(app(fs, c), 1) == at(1, u)
        assert at(1, follow(u, 3 if c == j else 4)) == dst
        assert follow(plug(decl(c)[2], fs), 1) == at(1, u)
    return f, m, arr(S, lift(old))


def replay(b, ctx, batch):
    """Certify both introductions at the raw assignment and join by setup."""
    f, m, target = setup(b)
    for t in (f, b):
        check_term(t, 1 + len(ctx), batch.n)
    for t in (m, target):
        check_term(t, 2 + len(ctx), batch.n)
    assert batch.valid(ctx)[0] == batch.all
    for c, d in ((j, D), (a, Y)):
        env = (d,) + ctx
        full = (decl(c), Y) + ctx
        assert batch.valid(full)[0] == batch.all
        assert batch.sorts(env, b).types.get(0) == batch.all
        assert batch.infer(env, f).types.get(arr(X, S)) == batch.all
        assert batch.sorts(full, target).types.get(0) == batch.all
        got = batch.infer(full, m)
        assert got.types.get(arr(S, lift(app(f, c)))) == batch.all


def closed(b, batch):
    """Use the closed identity I instead of s. No free name except g in M."""
    f, m, t = setup(b)
    fi = plug(f, I)
    # Discharge s under g. Abstract over g for the independent substitution.
    mi, ti = (inst(u, I, 1) for u in (m, t))
    assert plug(lam(decl(j), m), I)[2] == mi
    assert plug(pi(decl(j), t), I)[2] == ti
    assert batch.sorts((), plug(b, I)).types.get(0) == batch.all
    assert batch.infer((), fi).types.get(arr(X, S)) == batch.all
    for c in (j, a):
        env = (decl(c),)
        assert batch.valid(env)[0] == batch.all
        assert batch.sorts(env, ti).types.get(0) == batch.all
        assert batch.infer(env, mi).types.get(arr(S, app(fi, c))) == batch.all
        check_term(mi, 1, 2)
        check_term(ti, 1, 2)


def finite():
    """Full R assignment sets, including the variant with only p g visible."""
    counts = Counter()
    for name, b in list(programs())[:2]:
        literal = Literal(1, 3)
        f, m, t = setup(b)
        k = pi(arr(t, S), app(x, lift(m)))
        p = pi(decl(j), k)
        assert literal.sorted((Y,), p)
        q = lam(S, app(z, y))
        assert not list(steps(q))
        for c in (j, a):
            env = (decl(c), Y)
            full = (decl(c), p, Y)
            assert literal.ep(env, m, t)
            assert (t in literal.types(env, m)) == (c == j or name == 'base')
            assert P in literal.types((Y,), f)
            r = arr(S, lift(k, 1, 1))
            # Inserting p between s and g shifts only the older free name.
            assert literal.ep(full, q, r)
            assert r in literal.types(full, q)
            for scope, subject, target in ((env, m, t), (full, q, r)):
                types = literal.types(scope, subject)
                gen = Batch(1, [3]).infer(scope, subject)
                assert not gen.uncertain
                assert types == set().union(*(ref['closure'](u) for u in gen.types))
                assert Batch(1, [3]).ep(scope, subject, target).yes
                counts['queries'] += 1
                counts['assignments'] += len(types)
        literal.types.cache_clear()
    return dict(counts)


def erasure():
    """Test every intermediate projection with good and ill-typed last input."""
    counts = Counter()
    literal = Literal(1, 3)
    ctx = (Y,)
    pool = [t for n in (1, 3, 5, 7) for t in raw(n, 1) if support(t)]
    pool += [pi(J, app(y, x, S, lam(S, x), S)), lam(S, y), arr(S, app(x, x))]
    for last in (S, app(S, S)):
        u = app(a, app(a, x, S), last)
        states = ref['closure'](u)
        assert x in states
        for w in sorted(states):
            assert set(steps(w)) == set(ref['steps'](w))
            assert w[0] != 'lam' and literal.types(ctx, w) <= {Y}
            counts['states'] += 1
            counts['untyped'] += not literal.types(ctx, w)
            for t in pool:
                inserted = plug(lift(t, 1, 1), w)
                types = literal.types(ctx, inserted)
                counts['probes'] += 1
                if types:
                    erased = literal.types(ctx, t)
                    assert all(erased & ref['closure'](v) for v in types)
                    counts['typed'] += 1
        # With the closed identity, a beta step can cross a mark only
        # when that mark already contains precisely I. Apply to w:J.
        for r in ref['closure'](plug(u, I)):
            assert r[0] != 'lam' or r == I
            assert literal.types((), r) <= {Y}
            assert literal.types((J,), app(r, x)) <= {J}
            assert x in ref['closure'](app(r, x))
            counts['closed_states'] += 1
        literal.types.cache_clear()
    # Merely having the same type does not give the required raw projection.
    other = lam(Y, lam(S, lam(J, x)))
    assert X0 in literal.types((), other)
    assert x not in ref['closure'](app(other, x, S))
    return dict(counts)


def delayed(n, tail):
    """Γ = N:1,z:U,k:(N→V)→0. N→V has sort 0 by 110."""
    V = arr(S, tail)
    U = V
    for _ in range(n):
        U = app(lam(S, x), U)
    assert follow(U, n) == V
    ctx = (arr(arr(y, V), S), U, ONE)

    def v(i):
        return 'v', i

    # H(w) = k (λd:N.w), G = H((λv:V.v) z).
    G = app(x, lam(z, app(lam(V, x), z)))
    F = lam(V, arr(S, app(y, lam(v(3), y))))
    # Under k, y:D, m:J, l, d:0.
    body = app(v(3), z, V, lift(F, 4), v(5), S)
    b = pi(J, pi(arr(arr(S, lift(G, 2)), S), app(x, lam(S, body))))
    return ctx, b, V, U


def run_delays():
    results = {}
    for name, tail in (('finite', S), ('stream', loop(arr(x, x)))):
        for n in (0, 1, 2, 4, 8, 16):
            ctx, b, V, U = delayed(n, tail)
            f, m, t = setup(b)
            small = Batch(2, [3193], cap=3, queries=20000)
            assert small.valid(ctx)[0] and small.sorts((D,) + ctx, b).types.get(0)
            assert small.sorts((), V).types == {0: 1, 1: 1}
            if n:
                assert small.sorts((), U).types == {0: 1}
            env = (Y,) + ctx
            checks = (small.sorts(env, b), small.infer(env, f),
                      small.infer((decl(a),) + env, m))
            assert all(r.some() or r.uncertain for r in checks)
            blind = ''.join('+' if r.some() else '?' for r in checks)
            assert blind == ('+++' if n < 3 else '???')
            large = Batch(2, [3193], cap=n+2, queries=60000)
            replay(b, ctx, large)
            assert large.ep((decl(a),) + env, m, t).yes
            results.setdefault(name, []).append([n, blind])
    return results


# All lambda annotations on the path from g are normal when written.
poly = pi(S, arr(x, x))
identity = lam(S, lam(x, x))
w = ('v', 3)
dynamic = arr(J, pi(S, pi(arr(x, S), pi(y, app(y, app(w, z, x))))))


def normal_path(b, batch):
    # R proof under s:Y,v:poly,y:dynamic. The argument s is used at the
    # domain of v D after reducing that domain to Y.
    B = arr(b, S)
    C = plug(b, app(y, D, z))
    # Under s,v,y,r:J,k,d:0.
    call = app(w, z, D, lam(D, arr(S, b)), ('v', 5), S)
    inner = pi(J, pi(arr(arr(S, lift(C)), S), app(x, lam(S, call))))
    # Under s,v,y,u:X replace the ignored argument by this inner product.
    f = lam(X, plug(B, app(x, app(x, w, S), lift(inner))))
    # Under s,g,d,v,y.
    m = lam(S, app(lam(poly, lam(dynamic, app(w, lift(f, 2, 2)))), identity, z))
    first = plug(lam(dynamic, f), identity)
    assert set(steps(first[1])) == {D}
    final = plug(first[2], x)
    for t in (f, inner):
        check_term(t, 3, 2)
    env = (dynamic, poly, Y)
    assert batch.valid(env)[0] == batch.all
    assert batch.sorts(env, inner).types.get(0) == batch.all
    assert batch.infer(env, f).types.get(arr(X, S)) == batch.all
    check_term(m, 2, 2)
    for c in (j, a):
        scope = (decl(c), Y)
        # Consume both normal actuals. The second declared domain
        # now needs two reductions to meet Y.
        assert follow(follow(m[2], 1), 1) == app(y, lift(final, 2))
        ty = lift(app(final, c), 2)
        assert batch.infer((S,) + scope, m[2]).types.get(ty) == batch.all
        # Pick the return before introducing d. Searching for it by comparing
        # the whole B0 can instead unfold an unrelated stream.
        witness = plug(B, app(j, x, S)) if c == j else B
        assert batch.sorts(scope, arr(S, lift(witness))).types.get(0) == batch.all
        payload = plug(plug(lam(dynamic, inner), identity)[2], x)
        arg = app(c, app(c, x, S), payload)
        assert follow(app(final, c), 1) == plug(B, arg)
        assert follow(arg, 3 if c == j else 4) == (app(j, x, S) if c == j else x)


def table_runs():
    assert set(steps(D)) == {Y} and set(steps(X)) == {X0}
    assert decl(a) in ref['steps'](decl(j)) and not list(steps(decl(a)))
    assert not any(list(steps(t)) for t in (S, poly, identity, dynamic, I, x))
    assert ref['closure'](plug(dynamic, identity)) == {plug(dynamic, identity), D, Y}
    codes = [i for i in range(4096) if i & 17 == 17]  # 0:0 and 000
    batch = Batch(2, codes, cap=5, queries=60000)
    assert batch.infer((), a).types == {X0: batch.all}
    assert batch.infer((), j).types.get(X) == batch.all
    counts = Counter()
    for name, b in programs():
        batch.clear()
        replay(b, (), batch)
        closed(b, batch)
        normal_path(b, batch)
        counts[name] += len(codes)
    return dict(counts)


if __name__ == '__main__':
    print(json.dumps(dict(finite=finite(), tables=table_runs(), delays=run_delays(),
                          erasure=erasure()), sort_keys=True))
