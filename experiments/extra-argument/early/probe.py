"""Bounded raw checks of both products, the packed type and the three-node subject.

Reuse the independently written de Bruijn machine from issue 72. Closed
parameters and discarded annotations remain opaque. Nothing here infers a type.
"""
from hashlib import sha256
import json
from pathlib import Path
import runpy

SOURCE = Path(__file__).resolve()
MACHINE = SOURCE.parents[1] / "literal" / "probe.py"
machine = runpy.run_path(str(MACHINE))
app, shift, head, stage, step = (machine[k] for k in ("app", "shift", "head", "stage", "step"))
LIMIT = 64
COUNT = 10
THUNK = ("lam", "r", 1)
CHOOSER = ("pi", "e", ("pi", 0, "e"))
GET = ("lam", "e", ("lam", 0, 1))


def product(i):
    return "pi", stage(i + 1), app(shift(stage(i + 1, True), 1), 0)


def expected(v):
    cap = ("pi", "r", shift(v, 2))
    arg = ("lam", CHOOSER, app(0, shift(cap, 1), shift(THUNK, 1)))
    return app(1, arg, THUNK), cap


def check(i, limit=LIMIT):
    first, n = head(stage(i), limit)
    if first is None:
        return ["UNKNOWN", n, 0, 0]
    if first != product(i):
        return ["REJECT", n, 0, 0]
    body, m = head(first[2], limit)
    if body is None:
        return ["UNKNOWN", n, m, 0]
    v = product(i + 1)
    late, cap = expected(v)
    if body != late or first[2] == body:
        return ["REJECT", n, m, 0]
    found, k = head(app(body[1][2], GET), limit)
    if found is None:
        return ["UNKNOWN", n, m, k]
    # In x:U the argument is x. V pre-dates its declaration.
    redex = app(("lam", shift(v, 1), THUNK), 0)
    ok = found == cap and step(redex) == THUNK
    return ["PASS" if ok else "REJECT", n, m, k]


def main():
    rows = [check(i) for i in range(COUNT)]
    body = head(product(0)[2], LIMIT)[0]
    controls = {
        "stale_product": body == expected(product(0))[0],
        "missed_lift": body[1][2][2][1][2] == ("pi", "r", shift(product(1), 2)),
        "e_annotation": body == app(body[1], ("lam", "e", 1)),
        "wrong_variable": body == app(body[1], ("lam", "r", 0)),
        "one_step": check(0, 1)[0],
    }
    print(json.dumps({
        "sha256": {key: sha256(path.read_bytes()).hexdigest()
                   for key, path in (("probe", SOURCE), ("machine", MACHINE))},
        "count": COUNT, "limit_per_phase": LIMIT,
        "columns": ["status", "outer_steps", "body_steps", "projection_steps"],
        "rows": rows, "controls": controls,
        "scope": "Raw finite prefix with opaque parameters. No typing or infinity inference."
    }, indent=2))


if __name__ == "__main__":
    main()
