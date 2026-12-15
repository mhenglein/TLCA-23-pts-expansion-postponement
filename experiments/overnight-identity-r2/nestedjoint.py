"""§§63–64. Supply after a declaration change and expose an exact nonnormal body."""
import json

from arguments import context, identity, normal
from check import S as e, ap, ar, head, lam, pi, raw
from predicate import pack
from returns import bind, redexes, under, weak_step
from selector import cone, tree
from send import expose, give, send


def domain(x):
    return ap(identity(e), x)


def body(x, y):
    return ap(identity(domain(x)), y)


def close(ds, expr):
    return bind(lam, ds, expr)


def product(ds, expr):
    return bind(pi, ds, expr)


slots = [("X", e), ("y", domain("X"))]
m = body("X", "y")
a = domain(e)
b = ap(identity(e), a)
value = body(a, b)
q = [("X", e), ("y", "X"), ("v", "X")]
j = close(q, give("X", "v"))
J = product(q, send("X", "v"))
l = lam("j", J, ap("j", "X", "y", m))


def generic():
    # The template and its second declaration can move independently.
    assert not redexes(raw(j)) and not redexes(raw(J))
    under([], tree)(j, J)
    under(slots, tree)(m, domain("X"))
    under(slots, tree)(l, ar(J, send("X", m)))
    outer = raw(close(slots, l))
    states = cone(outer)
    target = normal(raw(product(slots, ar(J, send("X", m)))))
    for t in states:
        assert normal(tree((), t)[0]) == target
    assert normal(raw(domain("X"), ("X",))) != e
    pending = raw(domain(a))
    given = tree((), raw(b))[0]
    assert pending not in cone(given) and given in cone(pending)
    return len(states)


def observe(x, y, w):
    typ = pi("T", e, ar("T", ar(ar(e, "T"), e)))
    return pi("k", typ, ap("k", x, y, lam("d", e, w)))


def one_query():
    # Before supplying X, the type of b does not even convert to I(e) X.
    f = close(slots, ar(e, observe("X", "y", m)))
    P = product(slots, e)
    H = pi("f", P, product(slots, ap("f", "X", "y")))
    o = pi("X", e, "X")
    ctx, names = context([("o", o)])
    under([], tree)(H, e)
    under([], tree)(f, P)
    for t in cone(raw(H)):
        assert tree((), t)[0] == e
    for t in cone(raw(f)):
        assert normal(tree((), t)[0]) == normal(raw(P))
    terms = [cone(raw(z)) for z in (H, f, a, b)]
    count = 0
    target = raw(observe(a, b, value))
    for h1 in terms[0]:
        for f1 in terms[1]:
            for a1 in terms[2]:
                for b1 in terms[3]:
                    n = ap(raw("o", names), h1, f1, a1, b1, e)
                    result = tree(ctx, n)[0]
                    assert result in cone(target)
                    assert tree(ctx, result)[0] == e
                    count += 1
    z = ap("o", H, f, a, b, e)
    assert tree(ctx, raw(z, names))[0] == target
    return count, len(cone(target))


def result(x, y):
    return ar(J, send(x, body(x, y)))


def nested():
    r1 = lam("X", e, ar(e, pi("y", domain("X"), ar(e, result("X", "y")))))
    r2 = lam("y", domain(a), ar(e, result(a, "y")))
    k1 = close([slots[0], ("d1", e), slots[1], ("d2", e)], l)
    part = ap(give(e, a), r1, k1, e)
    # Delay the operator and discarded family. Never reduce a copy of value.
    part_type = pi("y", domain(a), ar(e, result(a, "y")))
    op = ap(identity(part_type), part)
    fam = ap(identity(ar(e, e)), r2)
    ret = lam("u", a, ar(e, pack(a, "u")))
    expected = raw(ar(e, pack(a, value)))
    under([], tree)(part, part_type)
    lengths = []
    for k, family in ((part, r2), (op, r2), (op, fam)):
        call = ap(give(e, b), family, k, e, j, lam("u", a, e), ret)
        assert head(tree((), raw(call))[0]) == e
        lengths.append(expose(raw(call), expected))
    assert lengths[1] == lengths[0] + 1 and lengths[2] == lengths[1]
    assert redexes(raw(value)) > 0
    # Delay the payload itself. This changes the first product.
    delayed = lam("u", a, ar(e, pack(a, ap(identity(a), "u"))))
    call = ap(give(e, b), r2, part, e, j, lam("u", a, e), delayed)
    alt = ar(e, pack(a, ap(identity(a), value)))
    assert head(tree((), raw(call))[0]) == e
    assert expose(raw(call), raw(alt)) == lengths[0]
    assert normal(raw(alt)) == normal(expected) and raw(alt) != expected
    assert weak_step(raw(alt)) is None
    return lengths, redexes(raw(value))


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(dict(template=generic(), observation=one_query(), nested=nested()),
                     sort_keys=True))
