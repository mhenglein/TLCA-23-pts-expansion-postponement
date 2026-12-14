"""Route A. Can a finite computation on normal pieces cover every C107 input?"""
from collections import Counter
from functools import lru_cache
import json

from audit import Literal, raw, ref
from beta import head, head_step, inst, lift, steps
from checker import Batch, relations
from loops import S, x, y, z, app, arr, lam, loop, pi
from predicate import B, R, RP


def extend(env):
    # env maps actual indices to source indices. None marks a dummy.
    return (None, 0) + tuple(i+1 if i is not None else None for i in env)


@lru_cache(16384)
def mark(m, env=()):
    # There are two older variables w:ξ and t:w outside env.
    k = len(env)
    op = m[0]
    if op == 's':
        return m
    if op == 'v':
        return 'v', env.index(m[1])
    a = mark(m[1], env)
    if op == '@':
        return app(a, mark(m[2], env), ('v', k))
    return op, a, (op, ('v', k+2), mark(m[2], extend(env)))


def erase(m, env=()):
    k = len(env)
    op = m[0]
    if op == 's':
        return m
    if op == 'v':
        assert m[1] < k and env[m[1]] is not None
        return 'v', env[m[1]]
    if op in ('lam', 'pi'):
        assert m[2][:2] == (op, ('v', k+2))
        return op, erase(m[1], env), erase(m[2][2], extend(env))
    q = m[1]
    assert op == '@' and m[2] == ('v', k)
    if q[0] == 'lam':
        # The principal contraction has happened but the dummy is pending.
        assert q[1] == ('v', k+1)
        return erase(q[2], (None,) + env)
    assert q[0] == '@'
    return app(erase(q[1], env), erase(q[2], env))


def with_marker(n, code):
    src = relations(n)
    facts = {p for i, p in enumerate(src) if code >> i & 1}
    facts.add((n, n))
    facts.update((n, j, j) for j in range(n))
    return sum(1 << i for i, p in enumerate(relations(n+1)) if p in facts)


def free_of_identities(t):
    if len(t) == 2:
        return True
    if t[0] == 'lam' and t[2] == x:
        return False
    return free_of_identities(t[1]) and free_of_identities(t[2])


def closed_call(c, guard, b):
    def fixed_mark(t, free=0):
        # Specialize both oldest marker parameters to the same literal.
        u = mark(t, tuple(range(free)))
        return inst(inst(u, guard, free), guard, free)

    a, v, actual = map(fixed_mark, (D, Y, identity))
    body = fixed_mark(c, 1)
    assert v in ref['closure'](a)
    assert free_of_identities(actual) and not free_of_identities(identity)
    call = app(lam(a, body), actual)
    target = head_step(call, ref['beta'])
    assert target == fixed_mark(inst(c, identity)) and target[0] == 'pi'
    assert free_of_identities(call) and free_of_identities(target)
    assert b.infer((), actual).types.get(v) == 1
    assert b.ep((), call, S).yes and b.ep((), target, S).yes
    branches = set(steps(call)) | set(steps(target))
    assert branches and all(free_of_identities(u) for u in branches)
    small = pi(arr(D, S), app(x, y))
    variants = ref['closure'](app(lam(a, fixed_mark(small, 1)), actual))
    assert len(variants) == 12 and all(free_of_identities(u) for u in variants)
    return len(branches)


def finite():
    counts = Counter()
    env = (0,)
    terms = sum((raw(i, 1) for i in (1, 3, 5)), ())
    terms += (app(lam(S, x), x), pi(app(lam(S, S), S), app(lam(S, x), y)),
              lam(app(lam(S, S), S), app(lam(S, x), x)))
    for m in terms:
        reachable = ref['closure'](m)
        tagged = ref['closure'](mark(m, env))
        assert {mark(t, env) for t in reachable} <= tagged
        for t in tagged:
            assert free_of_identities(t)
            origin = erase(t, env)
            assert origin in reachable
            allowed = {origin, *ref['steps'](origin)}
            successors = list(ref['steps'](t))
            assert all(erase(v, env) in allowed for v in successors)
            if not successors:
                assert not list(ref['steps'](origin))
            counts['residuals'] += 1
    # Compare full assignment sets, including trailing type reductions.
    codes = (1, 3, 19, 231, 1029, 2199, 4095)
    for code in codes:
        old = Literal(2, code)
        new = Literal(3, with_marker(2, code))
        for m in terms:
            before = old.types((S,), m)
            after = new.types((S, x, ('s', 2)), mark(m, env))
            assert {mark(t, env) for t in before} <= after
            assert {erase(t, env) for t in after} == before
            counts['assignments'] += 1
        old.types.cache_clear()
        new.types.cache_clear()
    # Reusing the ambient sort as a marker can create false typings.
    facts = {(0,0), (1,1), (0,0,0), (1,0,0), (0,1,0)}
    code = sum(1 << i for i, p in enumerate(relations(2)) if p in facts)
    q = pi(('s', 1), ('s', 1))
    old = Literal(2, code)
    assert not old.types((), q) and old.sorted((x, S), mark(q))
    assert not Literal(3, with_marker(2, code)).types((x, ('s', 2)), mark(q))
    return counts


def varying():
    # The first stage forwards the open X, the second returns a product.
    tail = lam(B, loop(arr(S, x)))
    p = lam(B, app(lam(S, x), app(lift(tail), x)))
    b = Batch(1, [3])
    assert b.ep((), p, arr(B, S)).yes
    assert head(x) == x
    result = head(app(p, R))
    assert result == arr(S, loop(arr(S, x), 1))
    assert b.ep((), result, S).yes


def table_test():
    # All labelled two-sort signatures, with both sorts in the syntax.
    # Use closed judgments so no invalid source context enters a test.
    u = ('s', 1)
    original = Batch(2, range(4096))
    marked = Batch(3, [with_marker(2, c) for c in range(4096)])
    ctx = (x, ('s', 2))
    assert marked.valid(ctx) == (marked.all, 0)
    terms = {S, u}
    for s in (S, u):
        for a in (S, u):
            terms.update([pi(s, a), lam(s, a), app(lam(s, x), a), app(lam(s, a), a),
                          pi(s, app(lam(s, a), x)), lam(pi(s, a), app(x, s))])

    def assignments(batch, ctx, term, decode):
        out = batch.infer(ctx, term)
        assert not out.uncertain
        result = {}
        for ty, bits in out.types.items():
            for t in ref['closure'](ty):
                target = decode(t)
                result[target] = result.get(target, 0) | bits
        return result

    for m in terms:
        before = assignments(original, (), m, lambda t: t)
        after = assignments(marked, ctx, mark(m), erase)
        assert before == after
    return len(terms)*4096


def uses(t, depth, local=0):
    if t[0] == 's':
        return False
    if t[0] == 'v':
        return local <= t[1] < local+depth
    return uses(t[1], depth, local) or uses(t[2], depth, local+(t[0] != '@'))


def independent(m, depth=0):
    """Each redex function ignores all binders enclosing that redex."""
    if len(m) == 2:
        return True
    if m[0] == '@' and m[1][0] == 'lam' and uses(m[1], depth):
        return False
    return independent(m[1], depth) and independent(m[2], depth+(m[0] != '@'))


def head_controls():
    count = 0
    for size in (1, 3, 5, 7):
        for term in raw(size, 1):
            if independent(term) and (u := head_step(term, ref['beta'])) is not None:
                assert independent(u)
                count += 1
    # The same claim is false for reduction under a binder, even in ★.
    f = lam(arr(S, S), app(x, S))
    before = pi(S, app(f, lam(S, y)))
    after, = ref['steps'](before)
    assert independent(before) and not independent(after)
    assert S in Literal(1, 3).types((), before)
    # An image can contribute its own internal binder but cannot use
    # the wrapper's binder as the free variable of a redex function.
    image = app(lam(S, y), S)
    assert inst(pi(S, y), image) == pi(S, lift(image))
    assert independent(pi(S, lift(image))) and not independent(pi(S, image))
    return count


J = pi(S, pi(arr(x, S), pi(y, app(y, x))))
JP = pi(S, pi(arr(x, S), pi(y, app(y, app(lam(z, x), x)))))
D, Y = arr(J, JP), arr(J, J)
identity = lam(J, x)
xi = ('s', 1)


def predicate(c):
    # c is open at a single variable x:D. The older variables below
    # the translation are t:w, w:ξ (newest first).
    a, v, u = mark(D), mark(Y), mark(c, (0,))
    f = lam(a, arr(S, u))
    cast = app(lam(lift(a), x), x)
    m = inst(lift(u, 1, 1), cast)  # y:v, t:w, w:ξ
    observer = arr(arr(S, lift(m, 1, 1)), S)  # insert s:J below y
    # d:e, k:observer, y:v, s:J, t:w, w:ξ, h:D
    call = app(('v', 6), ('v', 3), lift(a, 4), lift(f, 4), z, S)
    test = pi(observer, app(x, lam(S, call)))
    b = pi(xi, pi(x, pi(J, pi(lift(v), test))))
    p = lam(B, app(x, D, lam(D, arr(S, b)), identity))
    return p, b


def replay():
    codes = [with_marker(1, 3)]
    b = Batch(2, codes, cap=16, queries=60000)
    ctx = (x, xi)
    t, source = mark(loop()), loop()
    assert b.ep(ctx, t, S).yes
    for _ in range(6):
        source = head_step(source, ref['beta'])
        t = head_step(t)
        assert erase(t) == source
        t = head_step(t)
        assert t == mark(source)
    assert b.ep(ctx, t, S).yes
    # A real non-normalizing instance, with a used parameter of type D.
    c = pi(arr(D, S), arr(app(x, y), loop()))
    assert b.ep((D,), c, S).yes and b.ep((Y,), c, S).yes
    p, body = predicate(c)
    assert b.ep((D,), body, S).yes
    assert b.infer((), p).types.get(arr(B, S)) == 1
    for op, arg in ((RP, app(lam(D, x), identity)), (R, identity)):
        result = app(p, op)
        for _ in range(5):
            result = head_step(result, ref['beta'])
        assert result == arr(S, inst(body, arg))
        assert b.ep((), result, S).yes
    # Eliminating the exposed identity cannot remove the marked loop.
    reduced = inst(body, identity)
    assert not independent(reduced)
    branches = set(steps(reduced))
    assert branches and all(not independent(u) for u in branches)
    two = closed_call(c, xi, Batch(2, codes, cap=16, queries=60000))
    one = closed_call(c, S, Batch(1, [3], cap=16, queries=60000))
    return len(branches), (one, two)


if __name__ == '__main__':
    varying()
    counts = finite()
    counts['table_assignments'] = table_test()
    counts['marked_branches'], counts['call_branches'] = replay()
    print(json.dumps(dict(status='PASS', head_steps=head_controls(), **counts), sort_keys=True))
