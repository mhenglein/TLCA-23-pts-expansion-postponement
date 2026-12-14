#!/usr/bin/env python3
"""Certify the finite Compatible criterion; never decide historical EP.

The predicates are transcribed from supplements/CloudPilot23.lean and
formal/FrontierResearch/SortPaths.lean. Joint is a least inductive relation,
NOT an equivalence or transitive closure. See README.md for the contracts.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys


MODEL_FILES = (
    "formal/FrontierResearch/SortPaths.lean",
    "supplements/CloudPilot23.lean",
)
ROOT = Path(__file__).resolve().parents[2]


def normalize(spec: dict) -> dict:
    """Validate a finite relation table and return its canonical JSON form."""
    if not isinstance(spec, dict) or set(spec) != {"sorts", "axioms", "rules"}:
        raise ValueError("specification must have exactly sorts, axioms, and rules")
    sorts = spec["sorts"]
    if not isinstance(sorts, list) or any(not isinstance(s, str) or not s for s in sorts):
        raise ValueError("sorts must be a list of nonempty strings")
    if len(set(sorts)) != len(sorts):
        raise ValueError("sort labels must be distinct")
    declared = set(sorts)
    result = {"sorts": sorted(sorts)}
    for field, arity in (("axioms", 2), ("rules", 3)):
        rows = spec[field]
        if not isinstance(rows, list):
            raise ValueError(f"{field} must be a list")
        relation = set()
        for row in rows:
            if (not isinstance(row, list) or len(row) != arity
                    or any(not isinstance(s, str) or s not in declared for s in row)):
                raise ValueError(f"every {field} row needs {arity} declared sort labels")
            relation.add(tuple(row))
        result[field] = [list(row) for row in sorted(relation)]
    return result


def analyze(spec: dict) -> dict:
    """Return exact finite predicates plus a separately checkable certificate."""
    spec = normalize(spec)
    sorts = spec["sorts"]
    axioms = [tuple(row) for row in spec["axioms"]]
    rules = [tuple(row) for row in spec["rules"]]
    rule_set = set(rules)
    joint: dict[tuple[str, str], dict] = {}

    def insert(pair, reason, **witness):
        if pair not in joint:
            joint[pair] = {"pair": list(pair), "reason": reason, **witness}

    for p in sorts:
        insert((p, p), "diag")
    for (source, p), (other, q) in product(axioms, repeat=2):
        if source == other:
            insert((p, q), "axiom", source=source)
    # Each insertion has already certified premises. There are at most n*n
    # insertions. A final pass with no insertion proves closure.
    while True:
        before = len(joint)
        for left, right in product(rules, repeat=2):
            i, j, p = left
            k, l, q = right
            if (i, k) in joint and (j, l) in joint:
                insert((p, q), "product", left=list(left), right=list(right))
        if len(joint) == before:
            break

    at_domain: dict[tuple[str, str], dict] = {}
    for (p, j), rule in product(axioms, rules):
        i, l, _ = rule
        if j == l:
            at_domain.setdefault((p, i), {
                "pair": [p, i], "axiom": [p, j], "rule": list(rule),
            })
    twin: dict[tuple[str, str], dict] = {}
    for p, q in sorted(joint):
        for i, k in product(sorts, repeat=2):
            if ((i, k) in joint and (p, i) in at_domain and (q, k) in at_domain):
                twin[(p, q)] = {"pair": [p, q], "domains": [i, k]}
                break

    def picks(old, new):
        return sorted({old} | ({new} if (old, new) not in twin else set()))

    pairs = []
    for left, right in product(rules, repeat=2):
        i, j, _ = left
        k, l, q = right
        if (i, k) not in joint or (j, l) not in joint:
            continue
        domains, codomains = picks(i, k), picks(j, l)
        candidates = [(s, t, q) for s, t in product(domains, codomains)]
        witness = next((list(row) for row in candidates if row in rule_set), None)
        pairs.append({
            "left": list(left), "right": list(right),
            "domain_choices": domains, "codomain_choices": codomains,
            "witness": witness,
        })

    functional = all(a != b or p == q for (a, p), (b, q) in product(axioms, repeat=2))
    functional &= all(left[:2] != right[:2] or left[2] == right[2]
                      for left, right in product(rules, repeat=2))
    compatible = all(row["witness"] is not None for row in pairs)
    return {
        "schema_version": 1,
        "specification": spec,
        "model_sha256": {p: sha256((ROOT / p).read_bytes()).hexdigest() for p in MODEL_FILES},
        "joint": list(joint.values()),
        "at_domain": [at_domain[pair] for pair in sorted(at_domain)],
        "twin": [twin[pair] for pair in sorted(twin)],
        "flags": {
            "functional": functional,
            "separated": all(p == q for p, q in twin),
            "compatible": compatible,
        },
        "rule_pairs": pairs,
        "verdict": {
            "criterion": "PASS" if compatible else "FAIL",
            "conflict": "EXCLUDED_BY_COMPATIBLE" if compatible else "UNKNOWN",
            "historical_ep": "UNKNOWN",
        },
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON specification file, or - for standard input")
    args = parser.parse_args()
    try:
        text = sys.stdin.read() if args.input == "-" else Path(args.input).read_text(encoding="utf-8")
        report = analyze(json.loads(text))
    except (OSError, ValueError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(report, indent=2, sort_keys=True, ensure_ascii=False))
    # A failed sufficient condition is a successful classification, not an
    # error and certainly not a refutation of expansion postponement.
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
