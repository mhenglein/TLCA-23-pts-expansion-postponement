#!/usr/bin/env python3
"""Independently check a finite Compatible certificate without running screen.

Derivation soundness plus closure proves exactness of the reported Joint.
All other relations and rule-pair obligations are checked by direct bounded
quantification. No optimized fixed-point implementation is shared.
"""
from __future__ import annotations

import argparse
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys


ROOT = Path(__file__).resolve().parents[2]
MODEL_FILES = ("formal/FrontierResearch/SortPaths.lean", "supplements/CloudPilot23.lean")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def keys(row, expected, label):
    require(isinstance(row, dict) and set(row) == set(expected), f"malformed {label}")


def verify(report: dict) -> None:
    """Raise ValueError for any malformed, incomplete, or unsound report."""
    keys(report, ("schema_version", "specification", "model_sha256", "joint", "at_domain",
                  "twin", "flags", "rule_pairs", "verdict"), "report")
    require(type(report["schema_version"]) is int and report["schema_version"] == 1,
            "unsupported certificate version")
    expected_hashes = {p: sha256((ROOT / p).read_bytes()).hexdigest() for p in MODEL_FILES}
    require(report["model_sha256"] == expected_hashes, "certificate refers to different Lean sources")
    spec = report["specification"]
    keys(spec, ("sorts", "axioms", "rules"), "specification")
    sorts = spec["sorts"]
    require(isinstance(sorts, list) and all(isinstance(s, str) and s for s in sorts), "invalid sorts")
    require(sorts == sorted(set(sorts)), "sorts must be canonical and distinct")

    def row_tuple(row, size):
        require(isinstance(row, list) and len(row) == size
                and all(isinstance(s, str) and s in sorts for s in row), "invalid relation tuple")
        return tuple(row)

    def relation(field, arity):
        rows = spec[field]
        require(isinstance(rows, list), f"invalid {field}")
        tuples = [row_tuple(row, arity) for row in rows]
        require(tuples == sorted(set(tuples)), f"noncanonical {field}")
        return set(tuples)

    axioms, rules = relation("axioms", 2), relation("rules", 3)
    for field in ("joint", "at_domain", "twin", "rule_pairs"):
        require(isinstance(report[field], list), f"invalid {field}")

    # Acyclic derivations prove every reported pair belongs to least Joint.
    joint = set()
    for row in report["joint"]:
        require(isinstance(row, dict), "invalid Joint derivation")
        reason = row.get("reason")
        fields = {"diag": ("pair", "reason"),
                  "axiom": ("pair", "reason", "source"),
                  "product": ("pair", "reason", "left", "right")}
        require(isinstance(reason, str) and reason in fields, "unknown Joint constructor")
        keys(row, fields[reason], "Joint derivation")
        p, q = pair = row_tuple(row["pair"], 2)
        require(pair not in joint, "duplicate Joint pair")
        if reason == "diag":
            require(p == q, "nondiagonal diag proof")
        elif reason == "axiom":
            source = row["source"]
            require(isinstance(source, str) and (source, p) in axioms and (source, q) in axioms,
                    "missing axiom premise")
        else:
            left, right = row_tuple(row["left"], 3), row_tuple(row["right"], 3)
            require(left in rules and right in rules and (left[2], right[2]) == pair,
                    "invalid product rules")
            require((left[0], right[0]) in joint and (left[1], right[1]) in joint,
                    "product premises must precede their conclusion")
        joint.add(pair)

    # Closure proves least Joint is contained in the report: no finite
    # derivation can escape a relation closed under all three constructors.
    require(all((s, s) in joint for s in sorts), "missing diagonal pair")
    for (a, p), (b, q) in product(axioms, repeat=2):
        require(a != b or (p, q) in joint, "Joint is not closed under axioms")
    for left, right in product(rules, repeat=2):
        if (left[0], right[0]) in joint and (left[1], right[1]) in joint:
            require((left[2], right[2]) in joint, "Joint is not closed under products")

    domains = set()
    for row in report["at_domain"]:
        keys(row, ("pair", "axiom", "rule"), "AtDomain witness")
        p, i = pair = row_tuple(row["pair"], 2)
        ax, rule = row_tuple(row["axiom"], 2), row_tuple(row["rule"], 3)
        require(pair not in domains, "duplicate AtDomain witness")
        require(ax in axioms and rule in rules and ax[0] == p and rule[0] == i and ax[1] == rule[1],
                "invalid AtDomain witness")
        domains.add(pair)
    expected_domains = {(p, i) for p, i in product(sorts, repeat=2)
                        if any((p, j) in axioms and (i, j, k) in rules
                               for j, k in product(sorts, repeat=2))}
    require(domains == expected_domains, "incomplete AtDomain relation")

    twins = set()
    for row in report["twin"]:
        keys(row, ("pair", "domains"), "Twin witness")
        p, q = pair = row_tuple(row["pair"], 2)
        i, k = row_tuple(row["domains"], 2)
        require(pair not in twins, "duplicate Twin witness")
        require(pair in joint and (i, k) in joint and (p, i) in domains and (q, k) in domains,
                "invalid Twin witness")
        twins.add(pair)
    expected_twins = {(p, q) for p, q in joint
                      if any((i, k) in joint and (p, i) in domains and (q, k) in domains
                             for i, k in product(sorts, repeat=2))}
    require(twins == expected_twins, "incomplete Twin relation")

    obligations = {(left, right) for left, right in product(rules, repeat=2)
                   if (left[0], right[0]) in joint and (left[1], right[1]) in joint}
    seen = set()
    compatible = True
    for row in report["rule_pairs"]:
        keys(row, ("left", "right", "domain_choices", "codomain_choices", "witness"), "rule pair")
        left, right = row_tuple(row["left"], 3), row_tuple(row["right"], 3)
        pair = left, right
        require(pair in obligations and pair not in seen, "unexpected or duplicate rule pair")
        seen.add(pair)
        i, j, _ = left
        k, l, q = right
        # This is the literal Pick definition, including equality of inputs.
        allowed_domains = {s for s in sorts if s == i or (s == k and (i, k) not in twins)}
        allowed_codomains = {t for t in sorts if t == j or (t == l and (j, l) not in twins)}
        require(row["domain_choices"] == sorted(allowed_domains), "incorrect domain choices")
        require(row["codomain_choices"] == sorted(allowed_codomains), "incorrect codomain choices")
        possible = {(s, t, q) for s in allowed_domains for t in allowed_codomains} & rules
        if row["witness"] is None:
            require(not possible, "false obstruction: a permitted rule exists")
            compatible = False
        else:
            require(row_tuple(row["witness"], 3) in possible, "invalid Compatible witness")
    require(seen == obligations, "missing ordered rule pair")

    flags = report["flags"]
    keys(flags, ("functional", "separated", "compatible"), "flags")
    require(all(type(value) is bool for value in flags.values()), "flags must be booleans")
    functional = all(len({p for a, p in axioms if a == source}) <= 1 for source in sorts)
    functional &= all(len({p for a, b, p in rules if (a, b) == (i, j)}) <= 1
                      for i, j in product(sorts, repeat=2))
    require(flags == {"functional": functional, "separated": all(p == q for p, q in twins),
                      "compatible": compatible}, "incorrect predicate flags")
    require(report["verdict"] == {
        "criterion": "PASS" if compatible else "FAIL",
        "conflict": "EXCLUDED_BY_COMPATIBLE" if compatible else "UNKNOWN",
        "historical_ep": "UNKNOWN",
    }, "incorrect or overstated verdict")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", help="JSON certificate file, or - for standard input")
    args = parser.parse_args()
    try:
        text = sys.stdin.read() if args.input == "-" else Path(args.input).read_text(encoding="utf-8")
        report = json.loads(text)
        verify(report)
    except (OSError, ValueError) as exc:
        print(f"ERROR: {exc}", file=sys.stderr)
        return 2
    print(json.dumps({"certificate": "PASS", "verdict": report["verdict"]}, sort_keys=True))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
