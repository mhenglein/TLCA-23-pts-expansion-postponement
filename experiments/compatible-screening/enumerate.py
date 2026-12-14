#!/usr/bin/env python3
"""Reproduce the complete two-sort screen and its independent checks.

This finite classification is complete for Compatible on labelled two-sort
tables. It is not a search over terms or a decision of historical EP.
"""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path

from reference import classify, classify_two_sort
from screen import analyze, MODEL_FILES, ROOT
from verifier import verify


HERE = Path(__file__).resolve().parent


def subsets(rows):
    for mask in range(1 << len(rows)):
        yield [list(row) for bit, row in enumerate(rows) if mask & (1 << bit)]


def facts(report):
    return {
        **report["flags"],
        **{field: {tuple(row["pair"]) for row in report[field]}
           for field in ("joint", "at_domain", "twin")},
        "obstructions": {(tuple(row["left"]), tuple(row["right"]))
                         for row in report["rule_pairs"] if row["witness"] is None},
    }


def compare(report):
    verify(report)
    if facts(report) != classify(report["specification"]):
        raise ValueError("production and independent closed-model oracle disagree")


def signature(spec, swap=False):
    def rename(s):
        return str(1 - int(s)) if swap else s
    return tuple(tuple(sorted(tuple(rename(s) for s in row) for row in spec[key]))
                 for key in ("axioms", "rules"))


def size_key(report):
    spec = report["specification"]
    return (len(spec["axioms"]) + len(spec["rules"]), len(spec["axioms"]), signature(spec))


def run() -> tuple[dict, dict]:
    counts = Counter()
    isomorphism_classes = set()
    minima = {}
    sorts = ["0", "1"]
    for axioms, rules in product(subsets(list(product(sorts, repeat=2))),
                                 subsets(list(product(sorts, repeat=3)))):
        report = analyze({"sorts": sorts, "axioms": axioms, "rules": rules})
        compare(report)
        simple = classify_two_sort(report["specification"])
        if facts(report) != simple:
            raise ValueError("production and two-sort characterization disagree")
        flags = report["flags"]
        counts["tables"] += 1
        for flag in ("functional", "separated", "compatible"):
            counts[flag] += flags[flag]
        counts["separated_nonfunctional"] += flags["separated"] and not flags["functional"]
        counts["compatible_nonseparated"] += flags["compatible"] and not flags["separated"]
        counts["outside_compatible"] += not flags["compatible"]
        spec = report["specification"]
        isomorphism_classes.add(min(signature(spec), signature(spec, swap=True)))
        if not flags["compatible"]:
            candidates = ["minimal-outside"]
            if ["0", "0"] in axioms and ["0", "0", "0"] in rules:
                candidates.append("minimal-self-typed")
            for name in candidates:
                if name not in minima or size_key(report) < size_key(minima[name]):
                    minima[name] = report

    controls = {}
    for path in sorted((HERE / "examples").glob("*.json")):
        report = analyze(json.loads(path.read_text(encoding="utf-8")))
        compare(report)
        controls[path.stem] = report
    for size in (0, 1):
        labels = [str(i) for i in range(size)]
        for axioms, rules in product(subsets(list(product(labels, repeat=2))),
                                     subsets(list(product(labels, repeat=3)))):
            report = analyze({"sorts": labels, "axioms": axioms, "rules": rules})
            compare(report)
            if not all(report["flags"].values()):
                raise ValueError("empty/one-sort boundary unexpectedly failed")

    sources = [ROOT / p for p in MODEL_FILES]
    sources += sorted(HERE.glob("*.py")) + sorted((HERE / "examples").glob("*.json"))
    summary = {
        "schema_version": 1,
        "checks": "PASS",
        "historical_ep": "UNKNOWN",
        "scope": "All 4096 labelled two-sort axiom/rule tables; finite criterion only, no term search.",
        "counts": dict(counts),
        "isomorphism_classes": len(isomorphism_classes),
        "boundary_tables_checked": 5,
        "oracles": ["acyclic certificates plus closure", "intersection of all closed relations",
                    "two-sort cell characterization"],
        "controls": {name: report["flags"] for name, report in controls.items()},
        "minimal_obstructions": {
            name: {"specification": report["specification"],
                   "entry_count": size_key(report)[0],
                   "failed_ordered_pairs": len(facts(report)["obstructions"]),
                   "historical_ep": "UNKNOWN"}
            for name, report in sorted(minima.items())
        },
        "source_sha256": {str(path.relative_to(ROOT)): sha256(path.read_bytes()).hexdigest()
                          for path in sources},
    }
    return summary, {**controls, **minima}


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="write deterministic summary and certificates here")
    args = parser.parse_args()
    summary, reports = run()
    if args.output is not None:
        args.output.mkdir(parents=True, exist_ok=True)
        for name, result in {"summary": summary, **reports}.items():
            (args.output / f"{name}.json").write_text(
                json.dumps(result, indent=2, sort_keys=True, ensure_ascii=False) + "\n", encoding="utf-8")
    print(json.dumps(summary, indent=2, sort_keys=True, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
