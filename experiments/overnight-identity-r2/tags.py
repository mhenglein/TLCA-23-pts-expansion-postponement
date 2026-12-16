"""§§59–60. Generic lambda tests and independent changes inside the type tags."""
import json

from arguments import context, identity
from boundary import steps
from check import S as e, ap, ar, check, lam, pi, raw
from predicate import G, H, M, b, pack, ve
from returns import bind, redexes, under
from selector import cone, tree


def instance(kind, t, z):
    if kind == "delayed":
        return pack(t, ap(identity(t), z))
    if kind == "erased":
        return ap(lam("l", e, e), pack(t, z))
    assert kind == "plain"
    return pack(t, z)


def count_marks(d, z=0, depth=0):
    """The second integer in each mark is the number of storage edges used."""
    if not isinstance(d, tuple):
        return []
    tag, a, bdy, *store = d
    out = count_marks(a, z, depth)
    out.extend(count_marks(bdy, z+int(tag != "app"), depth))
    if tag == "lam":
        if bdy == z+1:
            out.append((z, depth))
        out.extend(count_marks(store[0], z+1, depth+1))
    return out


def decode(t, depth=0):
    # The target context ends in c:e→e, v:W, the source in T:e, z:T.
    if t == e:
        return e
    if isinstance(t, int):
        assert t < depth
        return t
    tag, f, a = t
    if tag == "app":
        if f == depth+1:
            assert a in cone(raw(M))
            return depth+1
        if f == depth:
            assert a == e
            return depth
    return tag, decode(f, depth), decode(a, depth+int(tag != "app"))


def test(kind):
    src = instance(kind, "T", "z")
    _, proof = check(lam("T", e, lam("z", "T", src)))
    marks = [k for _, k in count_marks(proof[2][2])]
    assert marks == ([] if kind == "delayed" else [0])
    src0 = raw(src, ("z", "T"))
    assert redexes(src0) == int(kind != "plain")
    end = e if kind == "erased" else raw(pack("T", "z"), ("z", "T"))
    assert {x for x in cone(src0) if not steps(x)} == {end}

    target = ap("c", M)
    n = ap(identity(e), e)
    w = ap(lam("x", e, ar(e, ap("c", n))), e)
    ds = [("c", ar(e, e)), ("v", w)]
    g, ns = context(ds)
    val = under(ds, tree)
    val(target, e)
    val(ve, ap("c", n))
    assert raw(ap("c", n), ns) in cone(raw(target, ns))
    assert raw(target, ns) not in cone(tree(g, raw(ve, ns))[0])
    states = cone(raw(instance(kind, target, ve), ns))
    assert {decode(t) for t in states} == cone(src0)
    assert all(tree(g, t)[0] == e for t in states)

    jt = ap("c", ap("j", "w"))
    body = instance(kind, jt, ap("z", e))
    decl = bind(pi, [("j", G), ("w", H), ("z", ar(e, jt)), ("r", ar(e, e))],
                ap("r", body))
    product = raw(pi("h", decl, b), ns)
    assert len(cone(product)) == len(cone(src0))
    assert all(tree(g, x)[0] == e for x in cone(product))
    if kind == "delayed":
        # In the open proof the argument has the exact annotation. The
        # specialized return only has a proper assignment reduction.
        under(ds + [("j", G), ("w", H), ("z", ar(e, jt))], tree)(ap("z", e), jt)
        val(ap(identity(target), ve), target)
    return dict(marks=marks, written_states=len(cone(product)), tagged_states=len(states))


if __name__ == "__main__":
    assert __debug__
    print(json.dumps({k: test(k) for k in ("delayed", "erased", "plain")}, sort_keys=True))
