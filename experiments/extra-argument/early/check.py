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
PREFIX = "FrontierResearch.ExtraArgument.Early"
MODULES = FORMAL.joinpath(*PREFIX.split("."))
ENV = dict(os.environ, LEAN_NUM_THREADS="1")


def capture(*args):
    return subprocess.check_output(args, cwd=FORMAL, env=ENV, text=True)


def bounded():
    raw = json.loads(capture(sys.executable, str(HERE / "probe.py")))
    saved = ROOT / "results/extra-argument/early/probe.json"
    if raw != json.loads(saved.read_text()):
        raise SystemExit("Probe source digest or results changed")
    if len(raw["rows"]) != 10 or any(row[0] != "PASS" for row in raw["rows"]):
        raise SystemExit("Incomplete bounded prefix")
    if raw["controls"] != {"stale_product": False, "missed_lift": False,
                           "e_annotation": False, "wrong_variable": False,
                           "one_step": "UNKNOWN"}:
        raise SystemExit("Unexpected negative or budget control")
    print("Bounded prefix and controls PASS", flush=True)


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
        if short in {"Frame.fixed", "threeNodes", "fixedNormal", "contract",
                     "Loose.shift", "Supply.lifted"}:
            if row != f"'{name}' does not depend on any axioms":
                raise SystemExit(f"Unexpected report for {name}: {row}")
            continue
        expected = {"propext"}
        if short not in {"restrictInput", "hShape", "cShape"}:
            expected.add("Quot.sound")
        if short in {"universal", "rootCriterion", "termCriterion"}:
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
    for top in ("Rigid", "Short"):
        subprocess.run(["lake", "build", f"+{PREFIX}.{top}"], cwd=FORMAL, env=ENV, check=True)
    axiom_check(names)
    for module in modules:
        subprocess.run(["lake", "env", "leanchecker", module], cwd=FORMAL, env=ENV, check=True)
        print("Kernel replay PASS", module, flush=True)


if __name__ == "__main__":
    main()
