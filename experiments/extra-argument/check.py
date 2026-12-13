"""Run the independent control, audit the scoped results and replay each new module."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FORMAL = ROOT / "formal"
AUDIT = HERE / "Audit.lean"
ENV = dict(os.environ, LEAN_NUM_THREADS="1")


def run(*args):
    return subprocess.check_output(args, text=True, cwd=FORMAL, env=ENV)


def expected(name):
    if name.endswith((".Mixed.declared", ".Mixed.visitsInBlock")):
        return set()
    axioms = {"propext"}
    if not name.endswith((".plainIndependent", ".alwaysStar")):
        axioms.add("Quot.sound")
    if name.endswith((".Bound.carries", ".Bound.bound", ".Bound.boundY")):
        axioms.add("Classical.choice")
    return axioms


def main():
    raw = json.loads(run(sys.executable, str(HERE / "probe.py")))
    if raw != json.loads((ROOT / "results/extra-argument/probe.json").read_text()):
        raise SystemExit("Unexpected probe output or source hash")
    if any(row["status"] != "PASS" for row in raw["raw"].values()):
        raise SystemExit("Incomplete prefix replay")
    print("Raw controls PASS. Three-sort, infinite fixed r:", raw["infinite_all_r_in_three_sort_table"], flush=True)

    version = (FORMAL / "lean-toolchain").read_text().strip().removeprefix("v")
    if not run("lake", "env", "lean", "--version").startswith(f"Lean (version {version},"):
        raise SystemExit("Unexpected Lean version")
    targets, names = [], []
    for path in sorted((FORMAL / "FrontierResearch/ExtraArgument").glob("*.lean")):
        targets.append("FrontierResearch.ExtraArgument." + path.stem)
        src = path.read_text()
        ns = re.search(r"^namespace (\S+)$", src, re.M)[1]
        names.extend(ns + "." + t for t in re.findall(r"^theorem (\w+)", src, re.M))
    listed = re.findall(r"^#print axioms (\S+)$", AUDIT.read_text(), re.M)
    if not names or len(set(names)) != len(names) or listed != names:
        raise SystemExit("Audit list does not cover the scoped public theorems")
    subprocess.run(["lake", "build", *("+" + m for m in targets)], cwd=FORMAL, env=ENV, check=True)
    rows = run("lake", "env", "lean", str(AUDIT)).splitlines()
    for name, row in zip(names, rows, strict=True):
        if not expected(name) and row == f"'{name}' does not depend on any axioms":
            continue
        match = re.fullmatch(r"'(.+)' depends on axioms: \[([^\]]+)\]", row)
        if not match or match[1] != name or set(match[2].split(", ")) != expected(name):
            raise SystemExit(f"Unexpected axiom report for {name}: {row}")
    print(f"Statement and axiom checks PASS ({len(names)} public theorems)", flush=True)
    for module in targets:
        subprocess.run(["lake", "env", "leanchecker", module], cwd=FORMAL, env=ENV, check=True)
        print("Kernel replay PASS", module, flush=True)


if __name__ == "__main__":
    main()
