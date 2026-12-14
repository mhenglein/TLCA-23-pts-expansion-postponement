"""Independent finite-model comparisons and certificate rejection tests.

Run from the repository root with:
    python3 -m unittest discover -s experiments/compatible-screening -p test_screen.py

The exhaustive test covers every labelled two-sort axiom/rule table. It
checks the finite screening predicates, not expansion postponement.
"""
from __future__ import annotations

from copy import deepcopy
from itertools import product
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import reference
import screen
import verifier


BOOL_FORK = {
    "sorts": ["0", "1"],
    "axioms": [[a, b] for a, b in product(["0", "1"], repeat=2)],
    "rules": [["0", "0", "0"], ["0", "0", "1"]],
}

THREE_SORT = {
    "sorts": ["e", "q", "r"],
    "axioms": [[s, s] for s in ["e", "q", "r"]],
    "rules": [
        ["e", "e", "e"],
        ["e", "e", "q"],
        ["q", "e", "q"],
        ["r", "q", "q"],
    ],
}

# A failed ordered pair need not fail with the two rules exchanged.
DIRECTIONAL = {
    "sorts": ["0", "1"],
    "axioms": deepcopy(BOOL_FORK["axioms"]),
    "rules": [["0", "0", "0"], ["0", "0", "1"], ["1", "1", "1"]],
}

# For 020 -> 101, only 001 repairs the target. Neither whole input rule
# supplies the needed target at permitted choices.
MIXED_REPAIR = {
    "sorts": ["0", "1", "2"],
    "axioms": [["0", "0"], ["0", "1"], ["0", "2"], ["1", "0"]],
    "rules": [
        ["0", "2", "0"], ["1", "2", "0"],
        ["0", "0", "1"], ["1", "0", "1"],
    ],
}


def relation(report: dict, key: str) -> set[tuple[str, str]]:
    return {tuple(row["pair"]) for row in report[key]}


def failed_pairs(report: dict) -> set[tuple[tuple[str, ...], tuple[str, ...]]]:
    return {
        (tuple(row["left"]), tuple(row["right"]))
        for row in report["rule_pairs"] if row["witness"] is None
    }


def rows_selected(entries: list[tuple[str, ...]], mask: int) -> list[list[str]]:
    return [list(row) for i, row in enumerate(entries) if mask & (1 << i)]


class ScreeningTests(unittest.TestCase):
    def assert_oracle(self, spec: dict, report: dict, oracle: dict) -> None:
        for key in ("joint", "at_domain", "twin"):
            self.assertEqual(relation(report, key), oracle[key], (spec, key))
        self.assertEqual(
            report["flags"],
            {key: oracle[key] for key in ("functional", "separated", "compatible")},
            spec,
        )
        self.assertEqual(failed_pairs(report), oracle["obstructions"], spec)
        self.assertEqual(report["verdict"], {
            "criterion": "PASS" if oracle["compatible"] else "FAIL",
            "conflict": "EXCLUDED_BY_COMPATIBLE" if oracle["compatible"] else "UNKNOWN",
            "historical_ep": "UNKNOWN",
        }, spec)

    def checked(self, spec: dict) -> dict:
        report = screen.analyze(spec)
        verifier.verify(report)
        self.assert_oracle(spec, report, reference.classify(spec))
        return report

    def test_all_labelled_two_sort_tables(self) -> None:
        axioms = list(product(["0", "1"], repeat=2))
        rules = list(product(["0", "1"], repeat=3))
        checked = 0
        for ax_mask in range(1 << len(axioms)):
            for rule_mask in range(1 << len(rules)):
                spec = {
                    "sorts": ["0", "1"],
                    "axioms": rows_selected(axioms, ax_mask),
                    "rules": rows_selected(rules, rule_mask),
                }
                with self.subTest(axioms=ax_mask, rules=rule_mask):
                    report = screen.analyze(spec)
                    verifier.verify(report)
                    general = reference.classify(spec)
                    special = reference.classify_two_sort(spec)
                    self.assertEqual(general, special)
                    self.assert_oracle(spec, report, general)
                checked += 1
        self.assertEqual(checked, 4096)

    def test_empty_and_one_sort_specs(self) -> None:
        empty = self.checked({"sorts": [], "axioms": [], "rules": []})
        self.assertEqual(empty["joint"], [])
        self.assertEqual(empty["flags"], {
            "functional": True, "separated": True, "compatible": True,
        })
        for axioms in ([], [["s", "s"]]):
            for rules in ([], [["s", "s", "s"]]):
                with self.subTest(axioms=axioms, rules=rules):
                    report = self.checked({"sorts": ["s"], "axioms": axioms, "rules": rules})
                    self.assertTrue(all(report["flags"].values()))

    def test_published_nonfunctional_separated_control(self) -> None:
        report = self.checked(THREE_SORT)
        self.assertEqual(report["flags"], {
            "functional": False, "separated": True, "compatible": True,
        })
        self.assertIn(("e", "q"), relation(report, "joint"))
        self.assertNotIn(("e", "q"), relation(report, "twin"))

    def test_published_compatible_but_not_separated_control(self) -> None:
        report = self.checked(BOOL_FORK)
        self.assertEqual(report["flags"], {
            "functional": False, "separated": False, "compatible": True,
        })
        self.assertEqual(relation(report, "twin"), set(product(["0", "1"], repeat=2)))

    def test_joint_is_not_transitively_closed(self) -> None:
        spec = {
            "sorts": ["0", "1", "2"],
            "axioms": [["0", "0"], ["0", "1"], ["1", "1"], ["1", "2"]],
            "rules": [],
        }
        report = self.checked(spec)
        joints = relation(report, "joint")
        self.assertIn(("0", "1"), joints)
        self.assertIn(("1", "2"), joints)
        self.assertNotIn(("0", "2"), joints)
        self.assertNotIn(("2", "0"), joints)

    def test_product_joint_closure_requires_later_round(self) -> None:
        # J(a,b) is an axiom pair. The first rule pair derives J(c,d),
        # after which the second pair can derive J(e,f).
        spec = {
            "sorts": ["a", "b", "c", "d", "e", "f"],
            "axioms": [["a", "a"], ["a", "b"]],
            "rules": [
                ["a", "a", "c"], ["b", "b", "d"],
                ["c", "c", "e"], ["d", "d", "f"],
            ],
        }
        report = screen.analyze(spec)
        verifier.verify(report)
        joints = relation(report, "joint")
        self.assertIn(("c", "d"), joints)
        self.assertIn(("e", "f"), joints)
        later = next(i for i, row in enumerate(report["joint"]) if row["pair"] == ["e", "f"])
        broken = deepcopy(report)
        broken["joint"].insert(0, broken["joint"].pop(later))
        with self.assertRaises(ValueError):
            verifier.verify(broken)

    def test_at_domain_keeps_the_correct_rule_input(self) -> None:
        spec = {
            "sorts": ["p", "j", "i", "k"],
            "axioms": [["p", "j"]],
            "rules": [["i", "j", "k"]],
        }
        report = screen.analyze(spec)
        verifier.verify(report)
        self.assertEqual(relation(report, "at_domain"), {("p", "i")})
        self.assertEqual(relation(report, "twin"), {("p", "p")})

    def test_mixed_input_repair_is_permitted(self) -> None:
        report = self.checked(MIXED_REPAIR)
        self.assertEqual(report["flags"], {
            "functional": False, "separated": False, "compatible": True,
        })
        row = next(row for row in report["rule_pairs"]
                   if row["left"] == ["0", "2", "0"]
                   and row["right"] == ["1", "0", "1"])
        self.assertEqual(row["witness"], ["0", "0", "1"])

    def test_failed_rule_pairs_are_ordered(self) -> None:
        report = self.checked(DIRECTIONAL)
        self.assertFalse(report["flags"]["compatible"])
        self.assertIn((("1", "1", "1"), ("0", "0", "0")), failed_pairs(report))
        self.assertNotIn((("0", "0", "0"), ("1", "1", "1")), failed_pairs(report))

    def test_normalizes_relation_rows_without_mutating_input(self) -> None:
        shuffled = {
            "sorts": list(reversed(THREE_SORT["sorts"])),
            "axioms": list(reversed(THREE_SORT["axioms"])) + [THREE_SORT["axioms"][0]],
            "rules": list(reversed(THREE_SORT["rules"])) + [THREE_SORT["rules"][0]],
        }
        before = deepcopy(shuffled)
        report = screen.analyze(shuffled)
        self.assertEqual(shuffled, before)
        self.assertEqual(report, screen.analyze(THREE_SORT))
        self.assertEqual(report, screen.analyze(shuffled))
        self.assertEqual(report["specification"], {
            "sorts": sorted(THREE_SORT["sorts"]),
            "axioms": sorted(THREE_SORT["axioms"]),
            "rules": sorted(THREE_SORT["rules"]),
        })

    def test_rejects_malformed_specifications(self) -> None:
        malformed = [
            None, [], True,
            {},
            {"sorts": [], "axioms": []},
            {"sorts": [], "axioms": [], "rules": [], "extra": True},
            {"sorts": "s", "axioms": [], "rules": []},
            {"sorts": [""], "axioms": [], "rules": []},
            {"sorts": [True], "axioms": [], "rules": []},
            {"sorts": ["s", "s"], "axioms": [], "rules": []},
            {"sorts": ["s"], "axioms": None, "rules": []},
            {"sorts": ["s"], "axioms": ["ss"], "rules": []},
            {"sorts": ["s"], "axioms": [["s"]], "rules": []},
            {"sorts": ["s"], "axioms": [["s", "s", "s"]], "rules": []},
            {"sorts": ["s"], "axioms": [["s", "unknown"]], "rules": []},
            {"sorts": ["s"], "axioms": [["s", False]], "rules": []},
            {"sorts": ["s"], "axioms": [], "rules": ["sss"]},
            {"sorts": ["s"], "axioms": [], "rules": [["s", "s"]]},
            {"sorts": ["s"], "axioms": [], "rules": [["s", "s", "unknown"]]},
        ]
        for spec in malformed:
            with self.subTest(spec=spec), self.assertRaises(ValueError):
                screen.analyze(spec)

    def test_rejects_tampered_positive_certificates(self) -> None:
        report = self.checked(BOOL_FORK)
        mutations = []
        for key in ("joint", "at_domain", "twin", "rule_pairs"):
            missing = deepcopy(report)
            missing[key].pop()
            mutations.append((f"missing {key}", missing))
            duplicate = deepcopy(report)
            duplicate[key].append(deepcopy(duplicate[key][0]))
            mutations.append((f"duplicate {key}", duplicate))
        for key in ("functional", "separated", "compatible"):
            broken = deepcopy(report)
            broken["flags"][key] = not broken["flags"][key]
            mutations.append((f"wrong {key}", broken))
        broken = deepcopy(report)
        next(row for row in broken["joint"] if row["pair"] == ["0", "1"])["reason"] = "diag"
        mutations.append(("off-diagonal reflexivity", broken))
        broken = deepcopy(report)
        broken["at_domain"][0]["rule"] = ["1", "1", "1"]
        mutations.append(("nonexistent AtDomain rule", broken))
        broken = deepcopy(report)
        broken["twin"][0]["domains"] = ["1", "1"]
        mutations.append(("nonexistent activation domains", broken))
        broken = deepcopy(report)
        row = next(row for row in broken["rule_pairs"] if row["right"][2] == "1")
        row["witness"] = ["0", "0", "0"]
        mutations.append(("wrong repair result sort", broken))
        broken = deepcopy(report)
        broken["rule_pairs"][0]["domain_choices"] = ["0", "1"]
        mutations.append(("forbidden additional choice", broken))
        broken = deepcopy(report)
        broken["rule_pairs"][0]["witness"] = None
        mutations.append(("false missing repair", broken))
        broken = deepcopy(report)
        broken["verdict"]["historical_ep"] = "PASS"
        mutations.append(("unsupported EP conclusion", broken))
        broken = deepcopy(report)
        key = next(iter(broken["model_sha256"]))
        broken["model_sha256"][key] = "0" * 64
        mutations.append(("changed definition hash", broken))
        for description, broken in mutations:
            with self.subTest(mutation=description), self.assertRaises(ValueError):
                verifier.verify(broken)

    def test_rejects_fabricated_negative_repair_witness(self) -> None:
        report = self.checked(DIRECTIONAL)
        row = next(row for row in report["rule_pairs"]
                   if row["left"] == ["1", "1", "1"]
                   and row["right"] == ["0", "0", "0"])
        # This rule is present, but its old input is forbidden by Twin.
        row["witness"] = ["0", "0", "0"]
        with self.assertRaises(ValueError):
            verifier.verify(report)

    def test_accepts_alternative_valid_certificate_witnesses(self) -> None:
        # A verifier must check the mathematics of a certificate, rather than
        # requiring the producer's particular deterministic witness choices.
        report = screen.analyze(BOOL_FORK)
        row = next(row for row in report["joint"] if row["pair"] == ["0", "1"])
        row["source"] = "1" if row["source"] == "0" else "0"
        row = report["at_domain"][0]
        row["rule"][2] = "1" if row["rule"][2] == "0" else "0"
        verifier.verify(report)

        no_activation = deepcopy(DIRECTIONAL)
        no_activation["axioms"] = []
        report = self.checked(no_activation)
        row = next(row for row in report["rule_pairs"]
                   if row["left"] == ["0", "0", "0"]
                   and row["right"] == ["1", "1", "1"])
        row["witness"] = ["1", "1", "1"]
        verifier.verify(report)

    def run_cli(self, name: str, argument: str, data: str | None = None) -> subprocess.CompletedProcess[str]:
        return subprocess.run(
            [sys.executable, str(HERE / name), argument],
            input=data, text=True, capture_output=True, check=False,
        )

    def test_cli_accepts_both_criterion_outcomes_without_claiming_ep(self) -> None:
        for spec in (BOOL_FORK, DIRECTIONAL):
            with self.subTest(spec=spec):
                result = self.run_cli("screen.py", "-", json.dumps(spec))
                self.assertEqual(result.returncode, 0, result.stderr)
                report = json.loads(result.stdout)
                verifier.verify(report)
                self.assertEqual(report["verdict"]["historical_ep"], "UNKNOWN")
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "input.json"
            path.write_text(json.dumps(THREE_SORT), encoding="utf-8")
            result = self.run_cli("screen.py", str(path))
            self.assertEqual(result.returncode, 0, result.stderr)
            self.assertEqual(json.loads(result.stdout), screen.analyze(THREE_SORT))

    def test_cli_rejects_invalid_json_and_invalid_specs(self) -> None:
        for data in ("{", "null", '{"sorts":["s"],"axioms":[],"rules":["sss"]}'):
            with self.subTest(data=data):
                result = self.run_cli("screen.py", "-", data)
                self.assertEqual(result.returncode, 2)
                self.assertTrue(result.stderr.strip())
                self.assertNotIn('"historical_ep": "PASS"', result.stdout)

    def test_verifier_cli_rejects_changed_report(self) -> None:
        with tempfile.TemporaryDirectory() as temporary:
            path = Path(temporary) / "report.json"
            report = screen.analyze(BOOL_FORK)
            path.write_text(json.dumps(report), encoding="utf-8")
            result = self.run_cli("verifier.py", str(path))
            self.assertEqual(result.returncode, 0, result.stderr)
            report["verdict"]["historical_ep"] = "PASS"
            path.write_text(json.dumps(report), encoding="utf-8")
            result = self.run_cli("verifier.py", str(path))
            self.assertEqual(result.returncode, 2)
            self.assertTrue(result.stderr.strip())


if __name__ == "__main__":
    unittest.main()
