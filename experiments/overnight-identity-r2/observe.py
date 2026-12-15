"""§53. Fixed normal observation with independently reducible inputs."""
import json

from arguments import identity, normal
from check import S as e, ap, ar, pi, raw, replace
from projection import Y, Z1, assignments, c0, delta, env, first, sorts, verify, z0
from returns import bind, redexes
from selector import cone


def test(y, w):
    return pi("l", ar(y, e), ap("l", w))


T = test(e, "t")
template = test(Y, first)
Q = bind(pi, Z1 + delta, ar(template, e))
ds = [("t", e), ("m", T)]


def observe(a, b):
    return pi("k", Q, ap("k", z0, c0, a, b))


def run():
    verify([], Q, e)
    assert redexes(raw(Q)) == 0
    g, names = env(ds)
    v, m = ap(identity(e), "t"), ap(identity(T), "m")
    tag = raw(observe(v, m), names)
    packed = raw(template, ("u", "c", "z", *names))
    for i, val in [(2, z0), (1, c0), (0, "t")]:
        packed = replace(packed, i, raw(val, names))
    assert raw(T, names) in cone(packed)
    assert redexes(tag) == 2
    cases = {raw(observe(a, b), names) for a in (v, "t") for b in (m, "m")}
    assert cone(tag) == cases
    assert all(e in sorts(g, t) for t in cases)
    # A sort and a product cannot be converted. These checks alone are only
    # on the chosen proof generator. Variable inversion justifies the exclusions.
    assert normal(raw(T, names))[0] == "pi"
    assert assignments(g, raw("t", names)) == {e}
    assert assignments(g, raw("m", names)) == {raw(T, names)}
    assert not sorts(g, raw(observe("t", "t"), names))
    assert not sorts(g, raw(observe("m", "m"), names))
    return dict(states=len(cases), crossed=2, q_redexes=redexes(raw(Q)))


if __name__ == "__main__":
    assert __debug__
    print(json.dumps(run(), sort_keys=True))
