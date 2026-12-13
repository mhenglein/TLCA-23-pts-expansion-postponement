"""Replay the scoped Lean proof. The shared import and audit files belong to the integrator."""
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
FOLDER = FORMAL / "FrontierResearch" / "WrappedCalls"
PREFIX = "FrontierResearch.WrappedCalls."
# Group by the exact axioms reported for each public theorem.
GROUPS = {
    "": """
        Descent.suffix Descent.clearSuffix Descent.frameMove Frames.Plain.up Occurrence.Back.up
        Occurrence.Wrap.ren Occurrence.Want.ren Projection.ofNeed Projection.clearPi
        Supply.Feed.step Supply.argument Supply.Twice.map Supply.Quiet.red
        Supply.Quiet.app Supply.Consume.feed Supply.Active.need
    """,
    "propext": "Occurrence.Back.comp",
    "Quot.sound": "Projection.Report.sub",
    "propext Classical.choice Quot.sound": """
        Chain.infinite Chain.necessary Checks.consequence Descent.accessible
        Descent.obstruction Descent.equalCase Descent.arbitraryCase Record.head Record.ofTyping
    """,
    "propext Quot.sound": """
        Chain.sorted Checks.untyped Checks.convertible Checks.shorter Checks.down
        Checks.finiteSteps Descent.child Descent.nextTyped FrameTest.impossible FrameTest.lengths
        FrameTest.neutral Frames.recoverVisit Frames.bound Frames.noSequence Loop.seedTyped Loop.supply
        Loop.result Loop.endless Loop.notAccessibleForNeed Loop.stops Loop.ignored Loop.rejected
        Occurrence.atCall Occurrence.Wrap.ready Occurrence.Want.ready Occurrence.lowerImage
        Occurrence.origin Occurrence.Wrap.typed Occurrence.Want.typed Projection.reflectProject
        Projection.Blocked.sub Projection.reflect Projection.ofRename Provenance.identityType
        Provenance.receiver Provenance.older Provenance.before Record.Safe.transfer Record.Safe.sub
        Record.Safe.ren Record.Extra.ren Record.Safe.inst Record.Safe.silent Record.fromProject
        Supply.Feed.map Supply.readySub Supply.Need.sub Supply.Quiet.lam Supply.Quiet.pi
        Supply.Consume.sub Supply.Active.sub
    """,
}


def run(*args, stdin=None):
    proc = subprocess.run(args, cwd=FORMAL, env=dict(os.environ, LEAN_NUM_THREADS="1"),
                          input=stdin, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise RuntimeError(proc.stdout[-3000:])
    return proc.stdout.strip()


def check():
    files = sorted(FOLDER.glob("*.lean"))
    modules = [PREFIX + f.stem for f in files]
    names = [f.stem + "." + name for f in files
             for name in re.findall(r"^theorem (\S+)", f.read_text(), re.MULTILINE)]
    expected = {name: set(group.split()) for group, entries in GROUPS.items()
                for name in entries.split()}
    if Counter(names) != Counter(word for group in GROUPS.values() for word in group.split()):
        raise ValueError("The scoped theorem inventory changed")
    version = run("lake", "env", "lean", "--version")
    if not version.startswith("Lean (version 4.33.1,"):
        raise ValueError(version)
    run("lake", "build", *("+" + module for module in modules))
    source = "\n".join(["import " + m for m in modules] +
                       ["#print axioms " + PREFIX + n for n in names])
    audit = run("lake", "env", "lean", "--stdin", stdin=source + "\n")
    for name in names:
        quoted = "'" + PREFIX + name + "'"
        match = re.search(re.escape(quoted) + r" depends on axioms: \[([^]]*)\]", audit)
        actual = set(match[1].split(", ")) if match else set()
        if not match and quoted + " does not depend on any axioms" not in audit:
            raise ValueError(f"Missing audit for {name}")
        if actual != expected[name]:
            raise ValueError(f"Unexpected axiom set for {name}: {actual}")
    for module in modules:
        print("Replaying", module, file=sys.stderr, flush=True)
        run("lake", "env", "leanchecker", module)
    return {"status": "PASS", "summary": f"{len(names)} exact audits and {len(files)} kernel replays",
            "lean": version, "python": sys.version.split()[0], "revision": run("git", "rev-parse", "HEAD"),
            "axioms": {key or "none": len(group.split()) for key, group in GROUPS.items()},
            "sha256": {str(f.relative_to(ROOT)): sha256(f.read_bytes()).hexdigest()
                       for f in files + [Path(__file__).resolve()]}}


if __name__ == "__main__":
    print(json.dumps(check(), sort_keys=True))
