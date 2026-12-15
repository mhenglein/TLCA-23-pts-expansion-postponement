"""A single test for historical EP within one table. See notes/route-a-repair.md."""
from collections import Counter
from itertools import product
import json

from audit import Literal, ref
from beta import head_step, inst, lift, steps
from checker import Batch, Decision
from forced import Table, both, labels, pairs
from loops import S, app, arr, lam, loop, pi, x, y

ONE = ('s', 1)
sorts = (S, ONE)
yes = Decision(1, 0, 0)


def profiles(t):
    """Shortest height for every nonempty set of R sorts of a rigid domain."""
    h = {v: 0 for v in t.ax if v}
    h.update({frozenset([i]): 0 for i in labels if t.ax[i]})
    for height in range(1, 5):
        new = {t.form(l, r) for l in h for r in h} - {frozenset()} - h.keys()
        if not new:
            return h
        h.update(dict.fromkeys(new, height))
    raise AssertionError("at most three distinct profiles")


def domains():
    counts = Counter()
    larger = 0
    for code in range(4096):
        t = Table(code)
        heights = profiles(t)
        spec = Literal(2, code)
        env = ()
        atoms = list(sorts)
        for i in labels:
            if t.ax[i]:
                atoms = [lift(a) for a in atoms] + [x]
                env = (sorts[i],) + env
        direct = {}
        for a in atoms + [arr(l, r) for l, r in product(atoms, repeat=2)]:
            profile = frozenset(k for op, k in spec.types(env, a) if op == 's')
            if profile:
                direct.setdefault(profile, int(a[0] == 'pi'))
        spec.types.cache_clear()
        # For row s use a minimal profile containing s. A smaller choice
        # only makes it harder to recover by switching the domain sort.
        needed = {a for a in heights for s in a
                  if not any(s in b and b < a for b in heights)}
        assert all(direct.get(a) == heights[a] for a in needed)
        if code == 225:
            assert heights == {frozenset([0]): 0, frozenset([1]): 1, both: 2}
        larger += direct != heights
        counts[max((heights[a] for a in needed), default=-1)] += 1
    assert larger == 74 and counts == {-1: 256, 0: 3398, 1: 442}
    return counts


def slots(t):
    """Given N:s and B:q, both B -> N -> B and (N -> B) -> e form."""
    return {(s, q, r, e) for s, q in pairs for r in t.ru[s, q] if t.ru[q, r]
            for e in labels if t.form({r}, t.ax[e])}


def covers(t, choices):
    if not all(t.ax) or {q for s, q, r, e in choices} != both:
        return False
    return all((s, q) in {(a, b) for a, b, r, e in choices}
               for s, q in pairs if t.ru[s, q] and not t.ru[s, 1-q])


def reference(code):
    # Independent enumeration via the literal relations. Require a report for
    # each column and a separate report for each incomplete, nonempty row.
    v = Literal(2, code)
    cells = {(s, q) for s, q, _ in v.ru}
    rows = {s for s in labels if all((s, q) in cells for q in labels)}
    reports = set()
    for s, q, r in v.ru:
        for a, b, _ in v.ru:
            if (q, r) != (a, b):
                continue
            for e, u in v.ax:
                if (r, u) in cells:
                    reports.add((s, q, r, e))

    def ready(rs):
        return ({a for a, _ in v.ax} == both and
                all(any(k == q for _, k, _, _ in rs) for q in labels) and
                all(s in rows or any(i == s and j == q for i, j, _, _ in rs)
                    for s, q in cells))

    return reports, ready(reports), any(ready({u for u in reports if u[-1] == e})
                                        for e in labels)


def screen():
    passed, candidates, fixed = [], [], []
    for code in range(4096):
        t = Table(code)
        c = slots(t)
        ok = covers(t, c)
        uniform = any(covers(t, {v for v in c if v[3] == e}) for e in labels)
        assert (c, ok, uniform) == reference(code)
        if ok:
            passed.append(t)
        if uniform:
            fixed.append(code)
        if t.losses():
            assert uniform and sum(not t.ru[k] for k in pairs) == 1
            candidates.append(t)
    assert (len(passed), len(candidates), len(fixed)) == (1385, 60, 1369)
    return passed, candidates, fixed


def var(i):
    return 'v', i


def probe(ctx, domain, function, n, b, e):
    """In ctx take U, W and N. B may use the new x:U, not the new f."""
    # Oldest first after ctx: x:U, f:W, k:(N -> B) -> e.
    receiver = arr(arr(lift(n, 2), lift(b, 1)), sorts[e])
    full = (receiver, lift(function), domain) + ctx
    body = app(y, var(2))
    kcall = app(lam(lift(b, 2), lam(lift(n, 4), y)), body)
    tail = lam(lift(n, 3), lift(body))
    assert head_step(kcall, ref['beta']) == tail == head_step(kcall, inst)
    src, dst = app(x, kcall), app(x, tail)
    assert dst in ref['steps'](src) and not list(steps(dst))
    return full, src, dst, sorts[e]


# An R-valid prefix X0:0, X1:1, c0:X0, c1:X1, newest first.
prefix = (y, y, ONE, S)
names = (var(3), var(2))
actuals = (y, x)


def hide(t, m, p):
    """Force p on a term admitting p. Reduce the projection twice to recover m."""
    u = min(t.ax[p])
    i = min(s for s, q, r, e in slots(t) if q == u)
    return app(lam(sorts[p], lam(lift(names[i]), y)), m, actuals[i])


def finite(tables):
    counts = Counter()
    for t in tables:
        v = Literal(2, t.code)
        batch = Batch(2, [t.code])
        choices = slots(t)
        # Use each eligible input cell. One receiver sort per cell suffices.
        for s, q in sorted({c[:2] for c in choices}):
            e = min(i for a, b, _, i in choices if (a, b) == (s, q))
            p = 1-q
            exclusive = not t.ru[s, p] and not t.functional
            m = names[q]
            if exclusive:
                m = next(w for w in (*sorts, *(arr(a, b) for a, b in product(names, repeat=2)))
                         if set(sorts) <= v.types(prefix, w))
            for j in ([q, p] if exclusive else [q]):
                # W=U -> J. Compare J and B through an explicit join.
                left, right = hide(t, m, j), hide(t, m, q)
                if j == q:
                    right = m
                assert v.types(prefix, left) == {sorts[j]}
                assert m in ref['closure'](left) & ref['closure'](right)
                domain = names[next(i for i in labels if t.ru[i, j])]
                # Keep N fresh, even if U or J already refers to a variable of sort s.
                full, src, dst, out = probe((sorts[s],) + prefix, lift(domain),
                                            lift(arr(domain, left)), x, lift(right, 2), e)
                if j != q:
                    assert not v.sorted(prefix, arr(names[s], left))
                    assert left not in ref['closure'](right) and right not in ref['closure'](left)
                    counts['incomparable'] += 1
                for term in (src, dst):
                    assert v.ep(full, term, out) and batch.ep(full, term, out) == yes
                counts['calls'] += 1
        v.types.cache_clear()
    return dict(counts)


def example():
    # Table 359. U and V have incompatible sorts before they join at 0.
    u, v = (app(lam(a, x), S) for a in (ONE, S))
    ctx, src, dst, out = probe((ONE, S), y, arr(y, u), x, v, 0)
    check = Literal(2, 359)
    assert check.types((), u) == {ONE} and check.types((), v) == {S}
    assert not check.sorted((ONE, S), arr(x, u))
    assert check.types(ctx, app(y, var(2))) == {u, S}
    assert check.types(ctx, dst[2]) == {arr(var(3), S)}
    assert check.types(ctx, src[2]) == {arr(var(3), v), arr(var(3), S)}
    for term in (src, dst):
        assert check.ep(ctx, term, out) and Batch(2, [359]).ep(ctx, term, out) == yes
    # Missing (1,1). Still cast a:Y to Y'=(lambda z:1.z)Y
    # by applying a projection and then c in X:0,Y:1,c:X,a:Y.
    b = app(lam(ONE, x), y)
    env = (y, y, ONE, S)
    assert check.types(env, x) == {var(2)}
    new = app(lam(lift(b), lam(var(4), y)), x, y)
    assert lift(b) in check.types(env, new) and check.ep(env, new, lift(b))
    assert Batch(2, [359]).ep(env, new, lift(b)) == yes


def gates(t, s, q):
    """Try k:(N -> V) -> e and k:(L -> N -> V) -> e."""
    for pad in (None, 0, 1):
        if pad is not None and not t.ax[pad]:
            continue
        inner = t.ru[s, q]
        outer = inner if pad is None else t.form({pad}, inner)
        for e in labels:
            if t.ru[q, e] and t.form(outer, t.ax[e]):
                yield pad, e


def auxiliary(t, s, q, u, v):
    """Add independent domains, k, x:U and f:W. Predict the assignment of f x."""
    pad, e = next(gates(t, s, q))
    domains = (sorts[s],) if pad is None else (sorts[s], sorts[pad])
    u, v = lift(u, len(domains)), lift(v, len(domains))
    d = arr(x, v)
    arg = lam(lift(x, 2), y)  # under k,y:V
    if pad is not None:
        d = arr(y, d)
        arg = lam(lift(y, 2), lift(arg))
    k = arr(d, sorts[e])
    # k, y:V  |- k (lambda ... . y)
    w = pi(lift(v), app(y, arg))
    full = (lift(w), lift(u), k) + domains + prefix
    return full, app(x, y), app(var(2), lift(arg)), pad


def check_gates(tables):
    padded = []
    checks = 0
    for t in tables:
        v = Literal(2, t.code)
        for s, q in pairs:
            if not t.ru[s, q] or t.ru[s, 1-q]:
                continue
            # First choose U:p and V:q incomparable but joining. Then try
            # breaking the join. A normal return alone does not suffice.
            m = next(w for w in (*sorts, *(arr(a, b) for a, b in product(names, repeat=2)))
                     if set(sorts) <= v.types(prefix, w))
            u, target = hide(t, m, 1-q), hide(t, m, q)
            for good in (True, False):
                ctx, term, result, pad = auxiliary(t, s, q, u if good else names[1-q], target)
                assert all(v.sorted(ctx[i+1:], c) for i, c in enumerate(ctx))
                assert not list(steps(result))
                assert v.types(ctx, term) == ({result} if good else set())
                assert v.sorted(ctx, result) == good
                assert Batch(2, [t.code]).ep(ctx, term, result) == Decision(int(good), int(not good), 0)
                checks += 1
            if pad is not None:
                padded.append(t.code)
        v.types.cache_clear()
    assert padded == [1566, 2151, 2166, 3606]
    return dict(checks=checks, padded=padded)


def forks(tables):
    """Split the copy loop at a direct step versus its head unfolding."""
    counts = Counter()
    for a in labels:
        pool = [t for t in tables if a in t.ax[a] and a in t.ru[a, a]]
        counts['table_operators'] += len(pool)
        b = Batch(2, [t.code for t in pool], cap=32, queries=60000)
        def paint(m):
            if m == S:
                return sorts[a]
            if len(m) == 2:
                return m
            return m[0], paint(m[1]), paint(m[2])
        w = paint(loop(arr(x, x)))
        tail = paint(loop(arr(x, x), 1))
        right = arr(tail, tail)
        first = w
        for _ in range(6):
            first = head_step(first, ref['beta'])
        assert first == right
        direct = list(dict.fromkeys(steps(w)))
        assert set(direct) == set(ref['steps'](w))
        for left in direct:
            b.clear()
            for sibling in (*sorts, *names):
                for end in labels:
                    def side(m):
                        return arr(sibling, m) if end else arr(m, sibling)
                    l, r = side(left), side(right)
                    for q in labels:
                        # s is the single incomplete row and q its allowed input.
                        mask = sum(1 << i for i, t in enumerate(pool)
                                   if any(t.ru[s, q] and not t.ru[s, 1-q] for s in labels))
                        if not mask:
                            continue
                        p = 1-q
                        lp = b.ep(prefix, l, sorts[p])
                        rq = b.ep(prefix, r, sorts[q])
                        counts['premises'] += mask.bit_count()
                        counts['pending'] += (mask & ~(lp.no | rq.no) &
                                              (lp.unknown | rq.unknown)).bit_count()
                        mask &= lp.yes & rq.yes
                        if not mask:
                            continue
                        # U=l and V=r join by confluence. Any recovery below U
                        # suffices, even if the chosen V is not reachable.
                        lq = b.ep(prefix, l, sorts[q])
                        counts['qualified'] += mask.bit_count()
                        counts['immediate'] += (mask & lq.yes).bit_count()
                        late = mask & ~lq.yes
                        if not late:
                            continue
                        # Search down the selected child, keeping its sibling.
                        u = left
                        for distance in range(1, 17):
                            v = head_step(u, inst)
                            if v is None:
                                break
                            assert v == head_step(u, ref['beta'])
                            u = v
                            found = b.ep(prefix, side(u), sorts[q]).yes & late
                            if found:
                                counts[f'steps_{distance}'] += found.bit_count()
                                late &= ~found
                            if not late:
                                break
                        if late:
                            counts['unresolved'] += late.bit_count()
    return dict(counts)


def streams():
    """Try to lose the only allowed sort in 3193. Projection and Pair versions."""
    t = Table(3193)
    base = loop(arr(x, S))
    first = arr(loop(arr(x, S), 1), S)
    blind = Batch(2, [3193], cap=32, queries=40000)
    depths = {}
    for n in (0, 1, 2, 4, 8, 16):
        left, endpoint = base, first
        for _ in range(n):
            left, endpoint = app(lam(S, x), arr(left, ONE)), arr(endpoint, ONE)
        right = app(lam(ONE, x), endpoint)
        a = left
        for _ in range(n):
            assert head_step(a, ref['beta']) == head_step(a, inst) == a[2]
            a = a[2][1]
        assert a == base
        for _ in range(6):
            assert head_step(a, inst) == head_step(a, ref['beta'])
            a = head_step(a, inst)
        assert a == first and head_step(right, ref['beta']) == endpoint

        full, src, dst, out = probe((ONE,) + prefix, lift(names[0]),
                                    lift(arr(names[0], left)), x, right, 1)
        ctx, call, result, pad = auxiliary(t, 1, 1, left, right)
        assert pad is None and not list(steps(result))
        blind.clear()
        # Check the directed repairs as well as blind search.
        for env, term, target in (((), left, S), ((), right, ONE), ((), endpoint, ONE)):
            assert blind.ep(env, term, target) == yes
        assert blind.ep((), left, ONE) == Decision(0, 1, 0)
        # All new declarations, including W and k, must be R-valid.
        assert blind.valid(full)[0] and blind.valid(ctx)[0]
        assert blind.ep(full, app(y, var(2)), left) == yes
        assert blind.ep(ctx, y, left) == yes
        assert blind.ep(ctx, call, result) == yes
        assert blind.ep(full, src, out) == yes
        for env in (ctx, full):
            assert blind.ep(env, arr(var(3), endpoint), ONE) == yes
        # A common reduct witnesses the joins in the two calls and at k.
        # A missing result here means only that the general search ran out.
        obs = []
        for env, term, target in ((ctx, call, result), (ctx, result, ONE),
                                  (full, src, out), (full, dst, out)):
            blind.clear()
            d = blind.ep(env, term, target)
            assert not d.no
            obs.append('+' if d.yes else '?')
        depths[n] = ''.join(obs)
    return depths


if __name__ == "__main__":
    passed, candidates, fixed = screen()
    example()
    print(json.dumps({
        "domains": domains(), "tables": len(passed), "fixed_receiver": len(fixed),
        "survivors": len(candidates),
        "missing_diagonal": sum(not all(t.ru[i, i] for i in labels) for t in candidates),
        "finite": finite(passed), "gates": check_gates(candidates),
        "forks": forks(candidates), "blind": streams(),
    }, sort_keys=True))
