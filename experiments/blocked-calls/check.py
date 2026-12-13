"""Build and replay the scoped proof from one root, with one Lean worker."""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[2]
FORMAL = ROOT / "formal"
FOLDER = FORMAL / "FrontierResearch" / "BlockedCalls"
PREFIX = "FrontierResearch.BlockedCalls."
ENTRY = PREFIX + "Full"
# Whitespace-normalized #check output, in filename and source order.
SIGNATURES = "63b9f63c1fed2893b985ead43a328adccff3d5249fc38ac0b0b7b36d62f6a3f7"
GROUPS = {
    "": """
        outsideWrap Book.report Covered.accessible chosen AtSupply.consume active Skew.active
        stepUnique Checked.noBlocked Silent.need Silent.active Hit.may Protect.fixed variables
    """,
    "propext": "positions freeHead noWrap noSupplies fresh",
    "propext Quot.sound": """
        Book.sub Book.ren Covered.ren mismatch loop unequal finiteMismatch opposite conversionOnly
        completeLoop unfolded typedSamples sameSample differentSample fullTransfer fullEngine
        Static.full allFull alternatives unfolding seed IdCheck.need IdCheck.blocked IdCheck.clean
        IdCheck.mix IdCheck.checked IdCheck.project IdCheck.via Split.compare Least.input skew
        reflect openSource atSort throughFree handlerReady projected matching cleanOfFree
        Static.child Static.walk readyRen twiceVar Hit.required atBinder Protect.up Protect.free
        Hit.reflect transportProject transportClean
    """,
    "propext Classical.choice Quot.sound": """
        criterion fromProject fromBlocked original indexedChecked engineInput engine indexedTests
        Least.last handlers indexed allMatching identitySite edgeSite newSite infiniteLoss least
        Least.ready Least.rigid Checked.atSort outgoing equivalence noEdge viaIff actual
        Input.typedRen singleImage
    """,
}


def run(*args, source=None):
    result = subprocess.run(args, input=source, text=True, cwd=FORMAL,
                            env=dict(os.environ, LEAN_NUM_THREADS="1"),
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(result.stdout[-3000:])
    return result.stdout.strip()


def verify(names, statements, audit):
    expected = {name: set(group.split()) for group, text in GROUPS.items() for name in text.split()}
    if Counter(names) != Counter(list(expected)):
        raise ValueError("The theorem inventory changed")
    digest = sha256(" ".join(statements.split()).encode()).hexdigest()
    if digest != SIGNATURES:
        raise ValueError(f"The #check signatures changed ({digest})")
    for name in names:
        subject = re.escape("'" + PREFIX + name + "'")
        match = re.search("^" + subject + r" depends on axioms: \[([^\]]*)\]$", audit, re.M)
        if match:
            actual = set(match[1].split(", "))
        elif re.search("^" + subject + " does not depend on any axioms$", audit, re.M):
            actual = set()
        else:
            raise ValueError(f"Missing axiom audit for {name}")
        if actual != expected[name]:
            raise ValueError(f"Unexpected axioms for {name} ({actual})")


def check():
    files = sorted(FOLDER.glob("*.lean"))
    names = []
    for file in files:
        declared = re.findall(r"^theorem (\S+)", file.read_text(), re.M)
        if not declared:
            raise ValueError(f"No checked declaration from {file.name}")
        names.extend(declared)
    version = run("lake", "env", "lean", "--version")
    if not version.startswith("Lean (version 4.33.1,"):
        raise ValueError(version)
    run("lake", "build", "+" + ENTRY)

    def inspect(verb):
        text = "\n".join(["import " + ENTRY] + [verb + PREFIX + n for n in names])
        return run("lake", "env", "lean", "-j1", "--stdin", source=text + "\n")

    verify(names, inspect("#check "), inspect("#print axioms "))
    print(f"Replaying {ENTRY} and its imports", file=sys.stderr, flush=True)
    run("lake", "env", "leanchecker", "--fresh", ENTRY)
    return {
        "status": "PASS",
        "revision": run("git", "rev-parse", "HEAD"),
        "lean": version, "python": sys.version.split()[0], "LEAN_NUM_THREADS": 1,
        "entry": ENTRY, "scoped_modules": len(files), "kernel": "leanchecker --fresh",
        "public_theorems": len(names), "normalized_check_sha256": SIGNATURES,
        "exact_axiom_sets": {group or "none": len(text.split()) for group, text in GROUPS.items()},
        "sha256": {str(f.relative_to(ROOT)): sha256(f.read_bytes()).hexdigest()
                   for f in files + [Path(__file__).resolve()]},
    }


if __name__ == "__main__":
    print(json.dumps(check(), indent=2, sort_keys=True))
