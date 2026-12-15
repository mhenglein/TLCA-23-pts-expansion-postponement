"""§38. Exposures with dependent results. Positive finite controls only."""
import json

from arguments import identity, normal
from boundary import steps
from check import S, ap, ar, head, lam, pi, raw, uses
from marked import descendants
from returns import A, D, D0, J, make_checker, under


def hidden(t):
    # A has type D0, and a domain in a function assignment can lower D to D0.
    return ap(lam("r", D, t), A)


def example():
    jp = D[3]
    dep = pi("f", ar(J, S), ap("f", "z"))
    cut = hidden(pi("z", jp, dep))
    fixed = pi("z", J, dep)
    old = hidden(pi("z", jp, ar(cut, dep)))
    new = pi("z", J, ar(fixed, dep))

    tree = make_checker()
    base = under([], tree)
    base(A, D0)
    for t in (jp, cut, fixed, old, new):
        base(t, S)
    sizes = []
    for x, y in [(cut, fixed), (old, new)]:
        source, target = raw(x), raw(y)
        assert source[0] == "app" and not steps(target)
        first = head(source)
        assert first[0] == "pi" and first[1] == raw(jp)
        assert first[1] != target[1] == raw(J)
        assert normal(source) == target
        assert uses(target[2], {0})  # first binder is indispensable
        terms = descendants(source)
        sizes.append(len(terms))
        for t in terms:
            p = head(t)
            assert p[0] == "pi" and uses(p[2], {0})
            assert p[1] in descendants(first[1])
            assert p[2] in descendants(first[2])
        assert target in terms
    assert head(raw(cut))[2] == raw(fixed)[2]
    assert head(raw(old))[2] != raw(new)[2]

    # The declaration in this product test is the only change to the subject.
    for w, v in [(old, cut), (new, fixed)]:
        here = under([("h", w), ("a", fixed), ("k", ar(J, S))], tree)
        two = lam("z", J, lam("d", S, ap("h", "z")))
        here(two, pi("z", J, ar(S, ar(v, dep))))
        full = lam("z", J, lam("d", S, ap("h", "z", "a", "k")))
        here(full, pi("z", J, ar(S, ap("k", "z"))))
        base(pi("h", w, pi("a", fixed, pi("k", ar(J, S),
             pi("test", ar(pi("z", J, ar(S, ap("k", "z"))), S),
                ap("test", full))))), S)

    # Principal old return J' and new J. They agree only after a step in J'.
    left = ap(lam("q", S, ar(ap(identity(S), J), jp)), S)
    base(left, S)
    base(D0, S)
    p, q = head(raw(left)), raw(D0)
    assert p[2] == raw(jp) and q[2] == raw(J)
    assert p[2] != q[2] and steps(p[2]) == {q[2]}
    assert not steps(q[2]) and p[2] not in descendants(q[2])
    assert ("pi", p[1], q[2]) in steps(p)
    assert raw(D) in descendants(raw(left))
    return dict(distinct_reducts=sizes, matching_before_lag=False,
                matching_after_one_return_step=True)


if __name__ == "__main__":
    print(json.dumps(example(), sort_keys=True))
