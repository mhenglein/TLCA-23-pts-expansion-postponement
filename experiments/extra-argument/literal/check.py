"""Check the bounded controls, the exact theorem and the local axiom inventory."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
FORMAL = ROOT / "formal"
PREFIX = "FrontierResearch.ExtraArgument.Literal"
MODULES = FORMAL.joinpath(*PREFIX.split("."))
ENV = dict(os.environ, LEAN_NUM_THREADS="1")


def capture(*args):
    return subprocess.check_output(args, cwd=FORMAL, env=ENV, text=True)


def main():
    raw = json.loads(capture(sys.executable, str(HERE / "probe.py")))
    saved = ROOT / "results/extra-argument/literal/probe.json"
    if raw != json.loads(saved.read_text()):
        raise SystemExit("Probe source digest or results changed")
    if len(raw["raw_prefix"]) != 10 or any(x[0] != "PASS" for x in raw["raw_prefix"]):
        raise SystemExit("Incomplete bounded prefix")
    if raw["controls"] != {"e_annotation": "REJECT", "wrong_variable": "REJECT",
                           "one_step": "UNKNOWN"}:
        raise SystemExit("Unexpected negative or budget control")
    print("Bounded prefix and controls PASS", flush=True)

    version = (FORMAL / "lean-toolchain").read_text().strip().removeprefix("v")
    if not capture("lake", "env", "lean", "--version").startswith(f"Lean (version {version},"):
        raise SystemExit("Lean version mismatch")
    modules, names = [], []
    for file in sorted(MODULES.glob("*.lean")):
        modules.append(f"{PREFIX}.{file.stem}")
        source = file.read_text()
        if f"namespace {PREFIX}\n" not in source:
            raise SystemExit(f"Unexpected namespace in {file.name}")
        names.extend(f"{PREFIX}.{t}" for t in re.findall(r"^theorem ([\w.]+)", source, re.M))
    audit = HERE / "Audit.lean"
    listed = re.findall(r"^#print axioms (\S+)$", audit.read_text(), re.M)
    if not names or names != listed or len(names) != len(set(names)):
        raise SystemExit("Public theorem list and audit disagree")
    subprocess.run(["lake", "build", "+" + PREFIX + ".Chain"], cwd=FORMAL, env=ENV, check=True)
    rows = capture("lake", "env", "lean", "-j1", str(audit)).splitlines()
    for name, row in zip(names, rows, strict=True):
        expected = {"propext"}
        if name.split(".")[-1] not in {"tableOK", "accepts", "empty", "declared"}:
            expected.add("Quot.sound")
        match = re.fullmatch(r"'(.+)' depends on axioms: \[([^\]]+)\]", row)
        if not match or match[1] != name or set(match[2].split(", ")) != expected:
            raise SystemExit(f"Unexpected axiom report for {name}: {row}")
    print(f"Statements and axiom sets PASS ({len(names)} public theorems)", flush=True)
    for module in modules:
        subprocess.run(["lake", "env", "leanchecker", module], cwd=FORMAL, env=ENV, check=True)
        print("Kernel replay PASS", module, flush=True)


if __name__ == "__main__":
    main()
