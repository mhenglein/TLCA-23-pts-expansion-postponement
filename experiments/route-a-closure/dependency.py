"""Can a dependent substitution permanently lose a required sort?"""
from collections import Counter
from itertools import product

from audit import Literal, ref
from beta import head_step, inst, lift, steps
from checker import Batch, check_term
from colours import pack, sort
from completion import hole_codes
from hunt import tables
from loops import S, app, arr, lam, loop, pi, x, y, z

U = sort(1)
i0, i1 = lam(S, x), lam(U, x)
a, b = app(i0, S), app(i1, S)


def telescope():
    # Oldest k, then g, then p. Declarations and argument are normal.
    t = pi(arr(S, S), arr(S, arr(app(x, S), S)))
    arg = lam(arr(S, S), lam(S, lam(app(y, S), y)))
    k = pi(arr(U, U), app(x, S))
    g = arr(arr(S, S), S)
    p = pi(t, app(y, app(x, i0, app(z, i1))))
    ctx = (p, g, k)
    m = app(x, arg)
    return ctx, m


def control():
    f = {(0, 0), (0, 1), (1, 1), (0, 0, 0), (1, 1, 1)}
    old = Literal(2, pack(2, f))
    ctx, m = telescope()
    assert all(not list(steps(t)) for t in (*ctx, m))
    assert all(old.sorted(ctx[i+1:], t) for i, t in enumerate(ctx))
    raw = inst(lift(ctx[0])[2], m[2])
    assert raw in old.types(ctx, m)
    subject = lam(a, app(lift(z), i1))
    red = app(y, subject)
    assert red in ref['closure'](raw)
    assert old.ep(ctx, red, S)
    good, bad = arr(a, S), arr(S, b)
    assert old.types(ctx, subject) == {good, arr(S, S)}
    assert old.types(ctx, bad) == {U}
    assert old.ep(ctx, subject, bad) and bad not in old.types(ctx, subject)


def mix():
    # Compare complete finite assignment sets modulo conversion. Normal
    # forms suffice only for these terminating fixtures.
    choices = [(S, app(i0, S)), (x, app(lam(y, x), x)),
               (lam(y, y), lam(y, app(lam(z, x), y)))]
    rows = Counter()
    for code in range(4096):
        old = Literal(2, code)
        for left, right in choices:
            heads = (lam(S, lam(x, left)), lam(a, lam(x, right)))
            assert heads[0] in ref['closure'](heads[1])
            answers = {}
            for i, u, v in product(range(2), repeat=3):
                t = app(heads[i], (S, a)[u], (S, a)[v])
                ts = old.types((), t)
                answers[i, u, v] = {p for p in ts if not list(ref['steps'](p))}
                assert bool(answers[i, u, v]) == bool(ts)
            if answers[0, 0, 0] and answers[1, 1, 1]:
                rows['pairs'] += 1
                for (i, u, v), types in answers.items():
                    assert types == answers[i, i, i]
                rows['mixed'] += 6
                rows['different_heads'] += answers[0, 0, 0] != answers[1, 1, 1]
        old.types.cache_clear()
    return dict(rows)


# C106. J' differs from J only in the body of the third product.
J = pi(S, pi(arr(x, S), pi(y, app(y, x))))
JP = pi(S, pi(arr(x, S), pi(y, app(y, app(lam(z, x), x)))))
D, Y = arr(J, JP), arr(J, J)
I = lam(J, x)
CAST = app(lam(D, x), I)
H = pi(arr(Y, S), pi(Y, arr(U, app(y, x))))


def gap(filled):
    # The four-sort table over the single old sort 0.
    f = {(0, 0), (0, 1), (1, 3)}
    for p, q in product(range(4), repeat=2):
        pair = {p, q}
        if pair == {2, 3} and not filled:
            continue
        c = 3 if pair == {0, 1} else 2 if 3 in pair and pair & {0, 1} else 0
        f.add((p, q, c))
    return pack(4, f)


def programs():
    # Old syntax under z:D. Use z in the inferred type, including below
    # the binder in a guarded C018 recursion. s:J, z s:J' in each payload.
    yield 'base', S
    use = app(y, x, S, i0, S)
    yield 'live', pi(J, use)
    for op in (arr(S, x), arr(x, S), arr(x, x)):
        # under z:D, s:J and recursive argument T:0.
        t = loop(arr(lift(use), op))
        yield 'stream', pi(J, t)
    body = S
    for _ in range(4):
        # b(z) = Πs:J. Πk:((0→previous[j])→0).
        #                k (λd:0. z s D (λv:D.0→previous[v]) i 0)
        f = lam(D, arr(S, body))
        receive = arr(arr(S, inst(body, CAST)), S)
        call = app(lift(z), z, D, f, I, S)
        body = pi(J, pi(receive, app(x, lam(S, call))))
        yield 'nested', body


def guard():
    assert set(steps(D)) == {Y} and not list(steps(H))
    assert I in ref['steps'](CAST)
    base = Batch(1, [3], cap=18, queries=40000)
    trial = Batch(4, [gap(False), gap(True)], cap=18, queries=40000)
    assert trial.valid((H,)) == (3, 0)
    assert base.infer((), I).types == {Y: 1}
    assert base.infer((), CAST).types.get(D) and Y in ref['closure'](D)
    out = Counter()
    for name, t in programs():
        check_term(t, 1, 1)
        f = lam(D, arr(S, t))
        assert base.ep((D,), t, S).yes, name
        assert base.infer((), f).types.get(arr(D, S))
        h0 = pi(Y, arr(U, app(f, x)))
        assert trial.valid((h0,)) == (3, 0)
        source = arr(U, arr(U, arr(S, inst(t, CAST))))
        assert trial.sorts((), source).types.get(2) == 3
        joint = arr(U, arr(U, arr(S, inst(t, I))))
        for v in (CAST, I):
            raw = app(f, v)
            expanded = arr(S, inst(t, v))
            assert head_step(raw, ref['beta']) == expanded
            assert base.ep((), raw, S).yes
            assert trial.sorts((), raw).types.get(0) == 3
            assert trial.sorts((), expanded).types.get(3) == 3, name
            initial = arr(U, arr(U, raw))
            assert trial.sorts((), initial).types == {0: 2}
            for h, args in ((H, [f]), (h0, [])):
                body = app(x, *args, v)
                m = lam(U, lift(body))
                assert trial.infer((h,), body).types.get(arr(U, raw)) == 3
                got = trial.infer((h,), m)
                # The filled table allows an immediate introduction.
                assert got.types.get(initial) == 2
                target = arr(U, arr(U, expanded))
                assert got.types.get(target, 0) & 1, (name, got.uncertain)
                assert trial.ep((h,), m, source).yes == 3, name
                out['trials'] += 1
                # Check the common reduct used by the final expansion.
                assert trial.ep((h,), m, joint).yes == 3
                if name in {'base', 'live'}:
                    old = Literal(4, gap(False))
                    yes = Literal(4, gap(True))
                    assert old.ep((h,), m, source)
                    assert initial not in old.types((h,), m)
                    assert initial in yes.types((h,), m)
                    assert yes.ep((h,), m, source)
                    if v == I and name == 'live':
                        assert source not in yes.types((h,), m)
                        out['filled_second_only'] += 1
                    out['literal'] += 1
                    old.types.cache_clear()
                    yes.types.cache_clear()
        # Close both calls at the literal 0. Also change k's domain alone,
        # contracting all copies of the supplied cast there, then test both.
        for requested in (source, joint):
            def close(v):
                return pi(H, pi(arr(requested, S), app(x, lam(U, app(z, f, v)))))

            left, right = close(CAST), close(I)
            assert right in ref['steps'](left)
            for closed in (left, right):
                check_term(closed, 0, 4)
                assert trial.ep((), closed, S).yes == 3
                out['closed'] += 1
                if name in {'base', 'live'}:
                    for enabled in (False, True):
                        spec = Literal(4, gap(enabled))
                        assert spec.ep((), closed, S)
                        out['closed_literal'] += 1
                        spec.types.cache_clear()
        out[name] += 1
    return dict(out)


def reject():
    # Without a product on the left, the gap can be permanent already
    # in ordinary typing. A gap alone cannot certify failure of EP.
    plain = Literal(4, gap(False))
    filled = Literal(4, gap(True))
    for v in (I, CAST):
        f = lam(D, S)
        m = lam(U, app(y, f, v))
        assert not plain.types((H,), m)
        assert filled.ep((H,), m, arr(U, arr(U, app(f, v))))
    trial = Batch(4, [gap(False), gap(True)], cap=4)
    for n in range(4):
        w = loop(x, n)
        f = lam(D, w)
        m = lam(U, app(y, f, I))
        assert trial.ep((), w, S).yes == 3
        answer = trial.ep((H,), m, arr(U, arr(U, app(f, I))))
        assert answer.yes == 2 and answer.unknown == 1
        for _ in range(6 + 2*n):
            w = head_step(w, ref['beta'])
        assert w == loop(x, n + 1)


def operators(n, infinite):
    # The same supplied F is applied at two inputs. Separate occurrences
    # of that input may take different reduction paths under binders.
    for d in range(n):
        for r in range(n):
            yield d, r, lam(sort(d), x)
            yield d, r, lam(sort(d), arr(x, x))
            yield d, r, lam(sort(d), pi(arr(x, S), arr(x, x)))
            yield d, r, lam(sort(d), pi(arr(x, S), pi(y, app(y, x))))
    if infinite:
        for body in (arr(y, x), arr(x, y)):
            f = lam(S, loop(body))
            yield 0, 0, f


def pairs(infinite):
    p = arr(S, S)
    if infinite:
        op = arr(x, x)
        t = loop(op)
        v = loop(op, 1)
        path = [t]
        for _ in range(6):
            path.append(head_step(path[-1], ref['beta']))
        assert path[-1] == arr(v, v)
    else:
        path = [app(lam(S, arr(x, x)), S), p]
    first, last = path[0], path[-1]
    hide = app(i1, last)
    delay = app(i0, first)
    if not infinite:
        yield [a, S], [b, S]
    yield path, [last]
    yield [delay, *path], [hide, last]
    yield [hide, last], [delay, *path]
    yield [arr(t, hide) for t in path] + [arr(last, last)], (
        [arr(hide, t) for t in path] + [arr(last, last)])


def calc(n, codes, infinite):
    out = Counter()
    batch = Batch(n, codes, cap=10, queries=50000)
    base = batch.mask[0, 0] & batch.mask[0, 0, 0] if infinite else batch.all
    out['tables'] = base.bit_count()
    for d, r, f in operators(n, infinite):
        batch.clear()
        dom, cod = sort(d), sort(r)
        family = arr(dom, cod)
        # h : ΠF:(d→r).Πv:d.F v, with both parameters in the result.
        h = pi(family, pi(dom, app(y, x)))
        check_term(h, 0, n)
        valid, uv = batch.valid((h,))
        assert not (base & uv & ~valid)
        fd = batch.ep((), f, family)
        assert not (base & valid & fd.unknown)
        ready = valid & base & fd.yes
        if not ready:
            continue
        for (lp, rp), expose in product(pairs(infinite), (False, True)):
            l, v = lp[0], rp[0]
            # Extend the arm at the very end by firing F on the join.
            assert lp[-1] == rp[-1]
            lts = [app(f, t) for t in lp] + [inst(f[2], lp[-1])]
            right = inst(f[2], v) if expose else app(f, v)
            assert lts[-1] == ref['beta'](f[2], rp[-1])
            for branch in (lts, rp):
                for p, q in zip(branch, branch[1:]):
                    assert q in ref['steps'](p)
            assert right in (app(f, v), ref['beta'](f[2], v))
            ok = batch.ep((), l, dom)
            assert not (ok.unknown & ready)
            for i in range(n):
                a0 = sort(i)
                target = arr(a0, right)
                types = batch.sorts((), target)
                source = ready & ok.yes & types.some()
                out['tests'] += ready.bit_count()
                out['source_unknown'] += (ready & ok.yes & types.uncertain & ~types.some()).bit_count()
                out['ordinary'] += source.bit_count()
                if not expose:
                    out['unexposed'] += source.bit_count()
                # Every sort observed on the right must remain at the
                # junction, independently of eligibility on the left.
                for k, mask in types.types.items():
                    direct = batch.sorts((), arr(a0, lts[-1]))
                    out['at_join'] += (ready & mask).bit_count()
                    missing = ready & mask & ~direct.types.get(k, 0)
                    out['join_unknown'] += (missing & direct.uncertain).bit_count()
                    if bad := missing & ~direct.uncertain:
                        idx = (bad & -bad).bit_length()-1
                        raise ValueError(('sort loss', n, codes[idx], target, lts[-1], k))
                # h F l is typed at F l, convertible to F v. D therefore
                # types the lambda at target. Look for both EP endings.
                if not source:
                    continue
                actual = lam(a0, app(y, f, l))
                check_term(actual, 1, n)
                need = source
                for depth, zt in enumerate(lts):
                    formed = batch.sorts((), arr(a0, zt))
                    if not depth:
                        blocked = need & ~formed.some() & ~formed.uncertain
                        out['raw_blocked'] += blocked.bit_count()
                        out['blocked_unexposed'] += (not expose) * blocked.bit_count()
                        out['raw_unknown'] += (need & ~formed.some() & formed.uncertain).bit_count()
                    if need & formed.some():
                        out['longest'] = max(out['longest'], depth)
                    need &= ~formed.some()
                    if not need:
                        break
                out['path'] += (source & ~need).bit_count()
                if need:
                    test = batch.ep((h,), actual, target)
                    out['other'] += (need & test.yes).bit_count()
                    out['unknown'] += (need & test.unknown).bit_count()
                    if bad := need & test.no:
                        idx = (bad & -bad).bit_length()-1
                        raise ValueError(('replay', n, codes[idx], h, actual, target))
                if not infinite and n == 2:
                    idx = (source & -source).bit_length() - 1
                    old = Literal(n, codes[idx])
                    assert old.ep((h,), actual, target)
                    out['audit'] += 1
                    out['audit_second_only'] += target not in old.types((h,), actual)
                    old.types.cache_clear()
    assert out['ordinary'] == out['path'] + out['other'] + out['unknown']
    assert not out['blocked_unexposed']
    return dict(out)


if __name__ == '__main__':
    control()
    reject()
    print('Mixed calls', mix(), flush=True)
    print('Controls passed. Fixed argument', guard(), flush=True)
    total = Counter()
    groups = [(n, tables(n), inf) for n in (2, 3, 4) for inf in (False, True)]
    groups.append((4, tuple(hole_codes()), True))
    for n, codes, inf in groups:
        row = calc(n, codes, inf)
        print(n, 'loops' if inf else 'finite', row, flush=True)
        total.update({key: value for key, value in row.items()
                      if key not in ('tables', 'longest')})
    print('Totals', dict(total))
