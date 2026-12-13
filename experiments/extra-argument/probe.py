"""Independent named-term β replay. No Lean imports or typing oracle."""
from functools import cache
import hashlib
import json
from pathlib import Path

LIMIT = 48
STAGES = 8
STAR = "★"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def app(f, *args):
    for a in args:
        f = ("@", f, a)
    return f


def lam(x, domain, body):
    return ("λ", x, domain, body)


def pi(x, domain, body):
    return ("Π", x, domain, body)


def arrow(a, b):
    return pi("_", a, b)


@cache
def free(t):
    if isinstance(t, str):
        return frozenset() if t in (STAR, "r") else frozenset([t])
    if t[0] == "@":
        return free(t[1]) | free(t[2])
    return free(t[2]) | (free(t[3]) - {t[1]})


def subst(t, x, a):
    if x not in free(t):
        return t
    if isinstance(t, str):
        return a
    if t[0] == "@":
        return app(subst(t[1], x, a), subst(t[2], x, a))
    tag, y, domain, body = t
    if y != x and x in free(body):
        # Fixtures use fresh names. Fail closed rather than capture a variable.
        require(y not in free(a), "capture")
        body = subst(body, x, a)
    return tag, y, subst(domain, x, a), body


def contract(t):
    require(t[0] == "@" and t[1][0] == "λ", "root redex expected")
    _, x, _, body = t[1]
    return subst(body, x, t[2])


def head_step(t):
    if t[0] != "@":
        return None
    if t[1][0] == "λ":
        return contract(t)
    g = head_step(t[1])
    return None if g is None else app(g, t[2])


def expose(t, limit):
    for count in range(limit + 1):
        if t[0] == "Π":
            return t, count
        if count == limit:
            break
        t = head_step(t)
        if t is None:
            break
    return None, "UNKNOWN"


# The loop with result ★ → ★, written with names, including annotations.
def power(t):
    return arrow(t, STAR)


pp = power(power("X"))
U = pi("X", STAR, arrow(arrow(pp, "X"), pp))
action = lam("x", U, app("p", app("f", app("x", "X", "f"))))
tau = lam("t", power(power(U)), lam("X", STAR,
    lam("f", arrow(pp, "X"), lam("p", power("X"), app("t", action)))))


def sigma(x):
    return app(x, U, tau)


def plus(p):
    return lam("x", U, app(p, app(tau, sigma("x"))))


def step(c):
    return lam("p", power(U), app(c, plus("p")))


induction = pi("x", U, arrow(app(sigma("x"), "p"), app("p", "x")))
omega = app(tau, lam("p", power(U), induction))
diag = pi("p", power(U), arrow(app(sigma("x"), "p"), app("p", app(tau, sigma("x")))))
family = arrow(STAR, STAR)
delta = lam("x", U, arrow(diag, family))


def recur(c, h):
    return app(c, delta, h, step(c))


def stream(f, i):
    c = lam("p", power(U), lam("h", induction, app("h", omega, plus("h"))))
    h = lam("x", U, lam("u", app(sigma("x"), delta),
        lam("c", diag, app(f, recur("c", "u")))))
    for _ in range(i):
        c, h = step(c), plus(h)
    return recur(c, h)


choice = pi("L", STAR, pi("X", STAR, arrow("X", STAR)))


def project(arg, field):
    selector = lam("L", STAR, lam("X", STAR, lam("x", "X", field)))
    term = app(arg, selector)
    for _ in range(4):
        term = head_step(term)
        require(term is not None, "projection stopped")
    return term


chooser = pi("A", STAR, arrow("A", STAR))


def layer(domain, annotation):
    last = lam("d", annotation, "y")
    arg = lam("b", chooser, app("b", arrow(annotation, domain), last))
    return pi("y", domain, app("k", arg, last))


def operator(mode, n):
    if mode == "mixed":
        block = layer("T", STAR)
        for _ in range(n):
            block = layer(block, "r")
        return lam("g", family, lam("L", STAR, app(lam("T", STAR, block), app("g", STAR))))
    x = app("g", arrow("L", STAR) if mode == "changing" else STAR)
    arg = x if mode == "plain" else lam("b", choice, app("b", "L", x, "y"))
    annot = STAR if mode == "plain" else "L"
    if mode == "changing":
        annot = app(lam("v", STAR, "v"), annot)
    body = app("k", arg, lam("d", annot, "y"))
    if mode == "changing":
        body = app(lam("w", STAR, body), STAR)
    return lam("g", family, lam("L", STAR, pi("y", x, body)))


def visit(t, k, annotation):
    match t:
        case ("Π", y, x, ("@", ("@", head, a), ("λ", d, l, z))) if (
            head == k and l == annotation and z == y and d != y and head != y
        ):
            return x, a
    return None


def inspect_layer(term, label):
    domain, a = visit(term, "k", label)
    require("y" in free(a), "missing y in three-sort argument")
    for field, expected in (("A", arrow(label, domain)), ("v", lam("d", label, "y"))):
        read = app(a, lam("A", STAR, lam("v", "A", field)))
        for _ in range(3):
            read = head_step(read)
            require(read is not None, "incomplete projection")
        require(read == expected, "wrong type or payload in three-sort argument")
    return domain


def replay(mode, n=0):
    f, label = operator(mode, n), STAR
    current = app(stream(f, 0), label)
    counts, internal, visits = [], 0, 0
    for i in range(STAGES):
        term, count = expose(current, LIMIT)
        if term is None:
            return {"status": "UNKNOWN", "visits": visits, "stopped_at": i}
        counts.append(count)
        new_label = arrow(label, STAR) if mode == "changing" else STAR
        expected = app(stream(f, i + 1), new_label)
        if mode == "changing":
            require(visit(term, "k", label) is None, "wrapper visible too soon")
            body = contract(term[3])
            ann = body[2][2]
            require(ann != label and contract(ann) == label, "annotation")
            term = pi(term[1], term[2], app(body[1], lam(body[2][1], contract(ann), body[2][3])))
            internal += 2
        if mode == "mixed":
            for _ in range(n):
                term = inspect_layer(term, "r")
            require(visit(term, "k", "r") is None, "e visit mistaken for r")
            current = inspect_layer(term, STAR)
            visits += n + 1
        else:
            current, a = visit(term, "k", label)
            require(("y" in free(a)) == (mode != "plain"), "dependence on y")
            if mode == "plain":
                require(a == expected, "plain argument")
            else:
                require(project(a, "X") == expected and project(a, "L") == label, "projections")
            visits += 1
        require(current == expected, "wrong next stage")
        label = new_label
    return {"status": "PASS", "visits": visits, "head_steps": counts, "internal_steps": internal}


def main():
    good = pi("y", STAR, app("k", "y", lam("d", STAR, "y")))
    require(visit(good, "k", STAR) == (STAR, "y"), "positive control")
    for bad in (app("k", "y", lam("d", STAR, "d")), app("k", lam("d", STAR, "y")),
                app("k", "y", lam("y", STAR, "y")), app("k", "y", lam("d", "r", "y"))):
        require(visit(pi("y", STAR, bad), "k", STAR) is None, "invalid visit accepted")
    require(expose(app(stream(operator("packed", 0), 0), STAR), 1) == (None, "UNKNOWN"), "fuel")
    data = {mode: replay(mode) for mode in ("plain", "packed", "changing")}
    for n in (0, 1, 3):
        data[f"mixed_{n}r_then_e"] = replay("mixed", n)
    t = arrow(STAR, STAR)
    for _ in range(8):
        t = layer(t, "r")
    for _ in range(8):
        t = inspect_layer(t, "r")
    require(t == arrow(STAR, STAR), "incorrect finite endpoint")
    print(json.dumps({"sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                      "stages": STAGES, "head_limit": LIMIT, "raw": data,
                      "finite_r_visits": 8, "positive": 1, "negative": 4, "one_step_budget": "UNKNOWN",
                      "infinite_all_r_in_three_sort_table": "UNKNOWN"}, indent=2))


if __name__ == "__main__":
    main()
