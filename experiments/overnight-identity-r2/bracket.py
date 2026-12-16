"""Selected paths at open domains in §31–32. No inference from failed search."""
import json

from arguments import identity
from boundary import steps
from check import P, S, ap, ar, lam, lift, pi, raw, replace, uses
from returns import bind, make_checker, redexes, under

RANGE = pi("g", ar("X", S), ap("g", "x"))
BASE = [("X", S), ("w0", pi("x", "X", RANGE))]
VALUES = ["X", lam("u", "X", RANGE), "x", ap("w0", "x")]


def slots(c, f, v):
    return [S, ar(c, S), c, ap(f, v)]


def subject(f, v, w):
    return pi("p", ar(ap(f, v), S), ap("p", w))


def walk(term, level):
    """Only select the pattern (lambda x:A. lambda d:e. b) x e.
    Check stability at the actual depth. Leave the payload application intact.
    """
    if not isinstance(term, tuple):
        return term, 0
    k, a, b = term
    if k == "app" and b == S and isinstance(a, tuple) and a[0] == "app":
        _, f, x = a
        if (isinstance(f, tuple) and f[0] == "lam" and
                isinstance(f[2], tuple) and f[2][:2] == ("lam", S)):
            assert not redexes(f[1]) and not uses(f[1], set(range(level)))
            middle = ap(replace(f[2], 0, x), S)
            end = replace(middle[1][2], 0, S)
            assert middle in steps(term) and end in steps(middle)
            return end, 2
    left, m = walk(a, level)
    right, n = walk(b, level + (k != "app"))
    return (k, left, right), m + n


def sample(sort):
    names = ("C", "F", "v", "w")
    data = list(zip(names, slots(*names[:3]), strict=True))
    code = subject(*names[1:])
    use = [ap(name, "x", S) for name in names]
    lifted = [(name, pi("x", "X", ar(S, t)))
              for name, t in zip(names, slots(*use[:3]), strict=True)]
    generic = pi("x", "X", subject(*use[1:]))
    actuals = [lam("x", "X", lam("d", S, v)) for v in VALUES]
    early = pi("x", "X", subject(*(ap(v, "x", S) for v in actuals[1:])))
    goal = pi("x", "X", subject(*VALUES[1:]))
    ctx = ("w0", "X")
    t, u = raw(early, ctx), raw(goal, ctx)
    assert redexes(u) == 1 and uses(u[2][1][1][1], {0})
    assert u[2][1][1][1][0] == "lam"  # function of F v captures x
    assert not redexes(raw(generic, names[::-1] + ctx))
    assert all(not redexes(raw(v, ctx)) for v in actuals)
    # The second run uses a distinct possible output for the entire product.
    first, last = (make_checker(other_output=m if sort == P else None)
                   for m in (t, u))
    under(data, first)(code, S)
    under(BASE + lifted, first)(generic, S)
    under(BASE, first)(early, sort)
    under(BASE, last)(goal, sort)
    out, count = walk(t, 0)
    assert out == u and count == 6
    # z gives an earlier result, even after the normal argument is supplied.
    # The original declaration for y cannot reduce back to this result.
    family = bind(pi, BASE + lifted, ar(S, generic))
    assert not redexes(raw(family))
    spine = ap("z", "X", "w0", *actuals, S)
    assert not redexes(raw(spine, ("z",) + ctx))
    tree = make_checker()
    extra = under(BASE + [("z", family)], tree)
    extra(spine, early)
    extra(lam("v", "X", ap(spine, "v")), early)
    before = under(BASE + [("y", goal)], tree)
    before(lam("v", "X", ap("y", "v")), goal)
    assert t != u and t not in steps(u)
    assert len(steps(u)) == 1 and all(not steps(s) for s in steps(u))
    # Open the two products at a *variable* in the extended context.
    left = replace(lift(t)[2], 0, 0)
    right = replace(lift(u)[2], 0, 0)
    assert walk(left, 1) == (right, count)
    return count


def unstable():
    # At level zero X is stable. At level one it can take a reducible actual.
    context = [("z", pi("X", S, ar("X", S)))]
    a = ap("z", "X", "x")
    b = ap(lam("v", "X", ap("z", "X", "v")), "x")
    ds = [("X", S), ("x", "X")]
    old, new = (bind(lam, ds, m) for m in (b, a))
    verify = under(context, make_checker())
    for term in (old, new):
        verify(term, context[0][1])
    assert steps(raw(old, ("z",))) == {raw(new, ("z",))}
    assert not steps(raw(new, ("z",)))
    # Substitution into the annotation X, with x still bound above the call.
    ann = raw(b, ("x", "X", "z"))[1][1]
    assert ann == 1 and not uses(ann, {0}) and uses(ann, {0, 1})
    assert steps(replace(ann, 1, raw(ap(identity(S), S)))) == {S}


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    unstable()
    print(json.dumps({"controlled_steps": [sample(s) for s in (S, P)],
                      "earlier_assignment": True, "unstable_under_two": True}))
