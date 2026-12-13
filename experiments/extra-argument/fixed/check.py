"""Check the raw controls, exported Lean theorems and kernel replay."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FORMAL = ROOT / "formal"
PREFIX = "FrontierResearch.ExtraArgument.Fixed"
MODULES = FORMAL.joinpath(*PREFIX.split("."))
ENV = dict(os.environ, LEAN_NUM_THREADS="1")


def capture(*args):
    return subprocess.check_output(args, cwd=FORMAL, env=ENV, text=True)


def bounded():
    raw = json.loads(capture(sys.executable, str(HERE / "probe.py")))
    saved = ROOT / "results/extra-argument/fixed/probe.json"
    if raw != json.loads(saved.read_text()):
        raise SystemExit("Probe source digest or results changed")
    if raw["controls"] != {"changed_sort": False, "same_product": True,
                           "two_initial_steps": True, "wrong_variable": False,
                           "zero_steps": "UNKNOWN"}:
        raise SystemExit("Unexpected exposure controls")
    if raw["first"] != {"product_with_lambda": 7, "product_failing_shape": 9,
                        "normal_product_failing_bodies": 9, "failing_check": 9,
                        "product_failing_check": 11, "product_failing_shape_by_7": "UNKNOWN"}:
        raise SystemExit("Unexpected syntax thresholds")
    if raw["limit"] != 11 or raw["typed_counterexample"] != "UNKNOWN":
        raise SystemExit("Unexpected scope or verdict")
    for i, count in enumerate((2, 12, 144, 2160, 36288, 653184)):
        if raw["raw_trees"][str(2 * i + 1)] != count:
            raise SystemExit("Raw tree count changed")
    print("Bounded syntax and exposure controls PASS", flush=True)


def inventory():
    modules, names = [], []
    for file in sorted(MODULES.glob("*.lean")):
        modules.append(f"{PREFIX}.{file.stem}")
        namespaces = []
        for line in file.read_text().splitlines():
            if line.startswith("namespace "):
                namespaces.append(line.split()[1])
            if line.startswith("end ") and namespaces.pop() != line.split()[1]:
                raise SystemExit(f"Unbalanced namespace in {file.name}")
            if match := re.match(r"^theorem ([\w.]+)", line):
                names.append(".".join([*namespaces, match[1]]))
        if namespaces:
            raise SystemExit(f"Unclosed namespace in {file.name}")
    return modules, names


def axiom_check(names):
    audit = HERE / "Audit.lean"
    listed = re.findall(r"^#print axioms (\S+)$", audit.read_text(), re.M)
    if not names or names != listed or len(names) != len(set(names)):
        raise SystemExit("Public theorem list and audit disagree")
    rows = capture("lake", "env", "lean", "-j1", str(audit)).splitlines()
    for name, row in zip(names, rows, strict=True):
        short = name.removeprefix(PREFIX + ".")
        if short in {"leaf", "splitNodes", "NF.frozen", "NonLam.ren", "NF.ren",
                     "Passive.lifted", "NonLam.sub", "NF.sub", "NF.inst", "sevenNF",
                     "sevenReturns", "size", "normal", "innerSize", "innerNormal", "eraseNF"}:
            if row != f"'{name}' does not depend on any axioms":
                raise SystemExit(f"Unexpected report for {name}: {row}")
            continue
        expected = {"propext"}
        if short not in {"shape", "sevenCheck", "gate", "inputs", "rightE",
                         "eraseSize", "eraseBodies"}:
            expected.add("Quot.sound")
        if short in {"stable", "first", "failure", "earlier", "inherited", "Returns.normalizes",
                     "covered", "good", "firstFailure", "context", "priorFailure", "iffFailure",
                     "arbitraryPosition", "sevenCriterion", "sharpCriterion", "sharpFailure", "fixedSharp",
                     "inferThree", "solveThree", "firstThree", "threeContext"}:
            expected.add("Classical.choice")
        match = re.fullmatch(r"'(.+)' depends on axioms: \[([^\]]+)\]", row)
        if not match or match[1] != name or set(match[2].split(", ")) != expected:
            raise SystemExit(f"Unexpected report for {name}: {row}")
    print(f"Statements, controls and axiom sets PASS ({len(names)} theorems)", flush=True)


def main():
    bounded()
    version = (FORMAL / "lean-toolchain").read_text().strip().removeprefix("v")
    if not capture("lake", "env", "lean", "--version").startswith(f"Lean (version {version},"):
        raise SystemExit("Lean version mismatch")
    modules, names = inventory()
    subprocess.run(["lake", "build", f"+{PREFIX}.Position"], cwd=FORMAL, env=ENV, check=True)
    axiom_check(names)
    for module in modules:
        subprocess.run(["lake", "env", "leanchecker", module], cwd=FORMAL, env=ENV, check=True)
        print("Kernel replay PASS", module, flush=True)


if __name__ == "__main__":
    main()
