"""Independent bounded replay of the two recurrences and the visit.

Use names for the closed parameters and opaque constructors for binder
types that are discarded by head contraction. The probe checks raw shapes
only. Lean checks the expanded terms and typing separately.
"""
from functools import cache
from hashlib import sha256
import json
from pathlib import Path

STAGES = 10
LIMIT = 64


def app(f, *args):
    for a in args:
        f = ("app", f, a)
    return f


def bind(args, t):
    for name, ty in reversed(args):
        t = ("lam", name, ty, t)
    return t


def pi(x, a, b):
    return ("pi", x, a, b)


def compile_term(t, env=("k",)):
    if isinstance(t, str):
        return env.index(t) if t in env else t
    if t[0] == "app":
        return app(compile_term(t[1], env), compile_term(t[2], env))
    tag, x, a, b = t
    return tag, compile_term(a, env), compile_term(b, (x,) + env)


def subst(t, j, a, remove=True):
    if isinstance(t, str):
        return t
    if isinstance(t, int):
        if remove:
            return shift(a, j) if t == j else t - (t > j)
        return t + a if t >= j else t
    tag, l, r = t
    return tag, subst(l, j, a, remove), subst(r, j + (tag != "app"), a, remove)


def shift(t, n):
    return subst(t, 0, n, False) if n else t


def step(t):
    if not isinstance(t, tuple) or t[0] != "app":
        return None
    _, f, a = t
    if isinstance(f, tuple) and f[0] == "lam":
        return subst(f[2], 0, a)
    left = step(f)
    return None if left is None else app(left, a)


def head(t, limit):
    for n in range(limit + 1):
        nxt = step(t)
        if nxt is None:
            return t, n
        if n == limit:
            return None, n
        t = nxt


# Named templates, all converted to indices before taking any steps.
xx = [("x", "U"), ("xp", app("Up", "x"))]
pb = [("p", "L"), ("b", app("M", "p"))]


def plus(w):
    return bind(xx, app(w, app("d", "x"), app("dp", "x", "xp")))


def advance(c):
    return bind(pb, app(c, plus("p"), plus("b")))


def call(w, u, v, c, cp):
    return app(w, "Delta", "delta", u, v, advance(c), advance(cp))


def action(label="r", last="y"):
    domain = pi("z", "T", app("B", "z"))
    chooser = pi("A", "e", pi("u", "A", "e"))
    thunk = bind([("dummy", label)], "y")
    arg = bind([("s", chooser)], app("s", pi("d", label, domain), thunk))
    return bind([("T", "e"), ("B", pi("t", "T", "e")), ("y", domain)],
                app("k", arg, bind([("dummy", label)], last)))


@cache
def cpart(i, second):
    if i:
        return advance(cpart(i-1, second))
    inputs = pb + [("h", app("J", "p", "b")), ("hp", app("Jp", "p", "b", "h"))]
    return bind(inputs, app("hp" if second else "h", "Omega", "OmegaP", plus("h"), plus("hp")))


@cache
def hpart(i, second, variant):
    if i:
        return plus(hpart(i-1, second, variant))
    inputs = xx + [("u", app("sigmaDelta", "x")), ("v", app("sigmaDeltaP", "x", "xp", "u")),
                   ("c", app("E", "x", "xp")), ("cp", app("Ep", "x", "xp", "c"))]
    t = call("c", "u", "v", "c", "cp")
    b = call("cp", "u", "v", "c", "cp")
    if second:
        return bind(inputs, app(action(*variant), t, b))
    return bind(inputs, pi("y", t, app(b, "y")))


@cache
def stage(i, second=False, variant=("r", "y")):
    return compile_term(call(cpart(i, second), hpart(i, False, variant),
                             hpart(i, True, variant), cpart(i, False), cpart(i, True)))


def accepted(t, expected):
    if not isinstance(t, tuple) or t[:2] != ("pi", expected):
        return False
    b = t[2]
    return (isinstance(b, tuple) and b[0] == "app" and b[2] == ("lam", "r", 1)
            and isinstance(b[1], tuple) and b[1][:2] == ("app", 1))


def probe(i, variant=("r", "y"), limit=LIMIT):
    first, n = head(stage(i, False, variant), limit)
    if first is None:
        return "UNKNOWN", n, 0
    nxt = stage(i+1, False, variant)
    companion = stage(i+1, True, variant)
    assert first == ("pi", nxt, app(shift(companion, 1), 0))
    assert not accepted(first, nxt)
    body, m = head(first[2], limit)
    if body is None:
        return "UNKNOWN", n, m
    final = "pi", nxt, body
    if not accepted(final, nxt):
        return "REJECT", n, m
    assert not accepted(final, stage(i+2))
    assert not accepted(("pi", nxt, app(2, body[1][2], body[2])), nxt)
    arg = body[1][2]
    snd = compile_term(bind([("A", "e"), ("v", "A")], "v"))
    assert head(app(arg, snd, "e"), limit)[0] == 0
    return "PASS", n, m


def main():
    rows = [probe(i) for i in range(STAGES)]
    controls = {"e_annotation": probe(0, ("e", "y"))[0],
                "wrong_variable": probe(0, ("r", "dummy"))[0],
                "one_step": probe(0, limit=1)[0]}
    assert list(controls.values()) == ["REJECT", "REJECT", "UNKNOWN"]
    print(json.dumps({"source_sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
                      "stage_count": STAGES, "budget_per_phase": LIMIT,
                      "columns": ["status", "outer_steps", "under_y_steps"],
                      "raw_prefix": rows, "controls": controls,
                      "scope": "Bounded raw replay with opaque annotations. No typing or infinity test."},
                     indent=2))


if __name__ == "__main__":
    main()
