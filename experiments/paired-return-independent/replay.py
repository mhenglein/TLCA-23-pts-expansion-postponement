"""Replay via Lean stdin, rebuilding imported modules in a fresh directory by default."""

import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
from syntax import lean_syntax

HERE = Path(__file__).resolve().parent
FORMAL = HERE.parents[1] / "formal"


def negative():
    note = (HERE / "negative.md").read_text(encoding="utf-8")
    blocks = re.findall(r"```lean\n(.*?)```", note, re.S)
    if len(blocks) != 6:
        raise ValueError("Expected six Lean blocks in negative.md")
    return "\n".join([blocks[0], lean_syntax(), *blocks[1:]])


# The only non-core import is FrontierResearch.Delay. Rebuild its short linear
# import chain in isolation. No .olean is taken from the local Lake build.
IMPORTS = "Rules Beta Regular Repair Application Subject Root Parallel Development Delay"


def rebuild(root, env):
    output = root / "FrontierResearch"
    output.mkdir()
    digest = hashlib.sha256()
    for name in IMPORTS.split():
        src = Path("FrontierResearch", f"{name}.lean")
        digest.update((FORMAL / src).read_bytes())
        subprocess.run(["lean", "-j1", "-o", str(output / f"{name}.olean"), str(src)],
                       cwd=FORMAL, env=env, check=True)
    print(f"Source SHA-256 (concatenated in import order) {digest.hexdigest()}", flush=True)


def kernel(src, args):
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    opts = ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--stdin"]
    print(f"Lean stdin, {len(src)} bytes, SHA-256 {hashlib.sha256(src).hexdigest()}", flush=True)
    if args.cached:
        cmd = ["lake", "env", *opts]
        result = subprocess.run(cmd, cwd=FORMAL, env=env, input=src, stdout=subprocess.PIPE)
    else:
        with tempfile.TemporaryDirectory(prefix="tlca23-proof-") as tmp:
            env["LEAN_PATH"] = tmp
            subprocess.run(["lean", "--version"], cwd=FORMAL, env=env, check=True)
            rebuild(Path(tmp), env)
            result = subprocess.run(opts, cwd=FORMAL, env=env, input=src, stdout=subprocess.PIPE)
    report = result.stdout.decode("utf-8")
    print(report, end="")
    result.check_returncode()
    names = ["negative", "reduceTarget"]
    if not args.negative:
        names.extend(["SeedProof.checked", "typedSeed", "closedWitness", "refutes", "historical"])
    for name in names:
        expected = f"'FrontierResearch.Paired.{name}' depends on axioms: [propext, Quot.sound]"
        if expected not in report:
            raise RuntimeError(f"missing or changed axiom report for {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--negative", action="store_true", help="check just the exclusion")
    parser.add_argument("--cached", action="store_true", help="use existing Lake imports")
    args = parser.parse_args()
    code = negative()
    code += """
#check negative
#check noEnding
#check reduceTarget
#print axioms negative
#print axioms reduceTarget
"""
    if not args.negative:
        from positive import positive
        code += "\n" + positive() + """
theorem closedWitness : D P [] counter e ∧ ¬ Final P [] counter e :=
  ⟨Subject.reduction typedSeed reaches, noEnding counter e .refl⟩

theorem refutes : ¬ EP P := reduceTarget typedSeed

theorem historical : ¬ (∀ (S : Type) (Q : Spec S), EP Q) :=
  fun h => refutes (h Unit P)

#check SeedProof.checked
#check typedSeed
#check closedWitness
#check refutes
#check historical
#print axioms SeedProof.checked
#print axioms typedSeed
#print axioms closedWitness
#print axioms refutes
#print axioms historical
"""
    code += "\nend FrontierResearch.Paired\n"
    kernel(code.encode("utf-8"), args)


if __name__ == "__main__":
    main()
