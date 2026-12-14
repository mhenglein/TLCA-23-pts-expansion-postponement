"""Finite evidence for compatible beta reduction of de Bruijn terms."""
from functools import lru_cache

# ('v', i), ('s', i), ('@', f, a), ('pi', A, B), ('lam', A, b).
# The right child of pi and lam binds index zero.
MAX_NODES = 24000
HEAD_FUEL = 96


class Limit(Exception):
    """Lack of a decision, never evidence of inequality or untypability."""


def bounded(term):
    stack = [term]
    for _ in range(MAX_NODES):
        if not stack:
            return term
        t = stack.pop()
        if len(t) == 3:
            stack.extend(t[1:])
    if stack:
        raise Limit("size")
    return term


@lru_cache(8192)
def lift(t, n=1, depth=0):
    if not n or t[0] == 's':
        return t
    if t[0] == 'v':
        return ('v', t[1] + n) if t[1] >= depth else t
    tag, x, y = t
    return tag, lift(x, n, depth), lift(y, n, depth + (tag != '@'))


@lru_cache(8192)
def inst(t, arg, depth=0):
    if t[0] == 's':
        return t
    if t[0] == 'v':
        if t[1] == depth:
            return lift(arg, depth)
        return 'v', t[1] - (t[1] > depth)
    tag, x, y = t
    return tag, inst(x, arg, depth), inst(y, arg, depth + (tag != '@'))


def steps(t):
    if len(t) == 2:
        return
    op, x, y = t
    if op == '@' and x[0] == 'lam':
        yield bounded(inst(x[2], y))
    for z in steps(x):
        yield op, z, y
    for z in steps(y):
        yield op, x, z


@lru_cache(8192)
def head(t):
    """Expose just the head. A divergent head is always inconclusive."""
    args = []
    for _ in range(HEAD_FUEL):
        while t[0] == '@':
            args.append(t[2])
            t = t[1]
        if not args or t[0] != 'lam':
            while args:
                t = '@', t, args.pop()
            return bounded(t)
        t = bounded(inst(t[2], args.pop()))
    raise Limit("head")


def head_step(t, beta=inst):
    """Take exactly one weak-head contraction, if available."""
    if t[0] != '@':
        return None
    _, f, a = t
    if f[0] == 'lam':
        return bounded(beta(f[2], a))
    u = head_step(f, beta)
    return bounded(('@', u, a)) if u is not None else None


def finite_meet(a, b, fuel=16):
    """A common prefix endpoint suffices even when neither head terminates."""
    sides = [{a}, {b}]
    cursors = [a, b]
    for _ in range(fuel):
        for i in range(2):
            if cursors[i] is not None:
                t = cursors[i] = head_step(cursors[i])
                if t is not None:
                    if t in sides[1-i]:
                        return True
                    sides[i].add(t)
    return False


@lru_cache(8192)
def joins(a, b, depth=64):
    """Produce a finite comparison at rigid heads, or raise Limit."""
    if a == b:
        return True
    if not depth:
        raise Limit("depth")
    try:
        a, b = head(a), head(b)
    except Limit:
        if finite_meet(a, b):
            return True
        raise
    if a == b:
        return True
    if a[0] != b[0] or len(a) == 2:
        return False
    return joins(a[1], b[1], depth - 1) and joins(a[2], b[2], depth - 1)


def reaches(src, dst, cap):
    todo = [src]
    seen = {src}
    for a in todo:
        if a == dst:
            return True
        for x in steps(a):
            if x == dst:
                return True
            if x not in seen:
                if len(seen) >= cap:
                    raise Limit("reachability")
                seen.add(x)
                todo.append(x)
    return False
