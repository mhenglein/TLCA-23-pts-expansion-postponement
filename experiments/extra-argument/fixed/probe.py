"""Bounded syntax check, independent of the Lean typing proofs.

Count ordered trees by size, with one variable leaf and one sort leaf.
The summary of a parent depends only on the summaries of the children.
The filter is necessary for an ordinary sort and deliberately incomplete.
"""
from collections import Counter
from dataclasses import dataclass
from hashlib import sha256
import json
from pathlib import Path

LIMIT = 11


@dataclass(frozen=True)
class Flags:
    top: str
    candidate: bool = True
    normal: bool = True
    bare: bool = True
    spine: bool = True
    check: bool = True
    bodies: bool = True
    shape: bool = True


def combine(op, l, r):
    # A sorted product has sorted children. A lambda cannot have a sort.
    candidate = op == "app" or op == "pi" and l.candidate and r.candidate
    normal = l.normal and r.normal and (op != "app" or l.top != "lam")
    bare = op != "lam" and l.bare and r.bare
    spine = op != "app" or l.spine and r.top != "lam"
    check = l.check and r.check and (op != "lam" or r.spine)
    bodies = l.bodies and r.bodies and (op != "lam" or r.top != "app")
    stable = l.normal or l.top != "app"
    shape = l.shape and r.shape
    if op == "lam":
        shape = shape and stable and r.top != "app"
    if op == "pi":
        shape = l.shape and (r.bare or stable and r.shape)
    return Flags(op, candidate, normal, bare, spine, check, bodies, shape)


def sizes():
    trees = {1: Counter([Flags("var"), Flags("sort")])}
    for n in range(3, LIMIT + 1, 2):
        row = Counter()
        for i in range(1, n - 1, 2):
            for l, count in trees[i].items():
                for r, mult in trees[n - 1 - i].items():
                    for op in ("app", "lam", "pi"):
                        row[combine(op, l, r)] += count * mult
        trees[n] = row

    def least(predicate, limit=LIMIT):
        for n, row in trees.items():
            if n <= limit and any(k.candidate and predicate(k) for k in row):
                return n
        return "UNKNOWN"

    return {
        "raw_trees": {str(n): row.total() for n, row in trees.items()},
        "first": {
            "product_with_lambda": least(lambda k: k.top == "pi" and not k.bare),
            "failing_check": least(lambda k: not k.check),
            "product_failing_check": least(lambda k: k.top == "pi" and not k.check),
            "product_failing_shape": least(lambda k: k.top == "pi" and not k.shape),
            "normal_product_failing_bodies": least(
                lambda k: k.top == "pi" and k.normal and not k.bodies
            ),
            "product_failing_shape_by_7": least(lambda k: k.top == "pi" and not k.shape, 7),
        },
    }


# Named syntax for the test only. All binders have distinct names and
# every contracted argument is a free atom distinct from every binder.
def inner(s, name):
    return ("pi", "w", "e", ("app", "k", ("lam", "d", s, name)))


def subst(t, name, atom):
    if isinstance(t, str):
        return atom if t == name else t
    if t[0] == "app":
        return ("app", subst(t[1], name, atom), subst(t[2], name, atom))
    if t[1] in {name, atom}:
        raise ValueError("Outside the fresh-binder test cases")
    return (t[0], t[1], subst(t[2], name, atom), subst(t[3], name, atom))


def steps(t):
    if isinstance(t, str):
        return
    if t[0] == "app" and t[1][0] == "lam":
        if not isinstance(t[2], str):
            raise ValueError("Expected an atom")
        yield subst(t[1][3], t[1][1], t[2])
    for i in range(1 if t[0] == "app" else 2, len(t)):
        for u in steps(t[i]):
            yield t[:i] + (u,) + t[i+1:]


def expose(t, budget):
    seen = {t}
    for _ in range(budget):
        seen.update({u for node in seen for u in steps(node)})
    return {x for x in seen if x[0] == "pi"}


def controls():
    # Z reduces under λz. The second sort symbol is a distinct table tag.
    z = ("app", ("lam", "v", "e", "v"), "V")
    calls = {s: ("app", ("lam", "z", z, inner(s, "z")), "x") for s in ("r", "tag")}
    results = {s: expose(t, 2) for s, t in calls.items()}
    return {
        "two_initial_steps": all(len(set(steps(t))) == 2 for t in calls.values()),
        "same_product": all(out == {inner(s, "x")} for s, out in results.items()),
        "changed_sort": inner("r", "x") in results["tag"],
        "wrong_variable": inner("tag", "w") in results["tag"],
        "zero_steps": "FOUND" if expose(calls["tag"], 0) else "UNKNOWN",
    }


if __name__ == "__main__":
    print(json.dumps({
        "sha256": sha256(Path(__file__).read_bytes()).hexdigest(),
        "limit": LIMIT,
        "controls": controls(),
        **sizes(),
        "typed_counterexample": "UNKNOWN",
    }, indent=2, sort_keys=True))
