"""Audit the closed-product results, including declarations in Example."""
from hashlib import sha256
import importlib.util
import json
from pathlib import Path
import re
import sys


HERE = Path(__file__).resolve()
SPEC = importlib.util.spec_from_file_location("scoped", HERE.parents[1] / "check.py")
scoped = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(scoped)
scoped.FOLDER /= "Product"
scoped.PREFIX += "Product."
scoped.ENTRY = scoped.PREFIX + "Finite"
scoped.SIGNATURES = "66ee396365adec9e9d1babfa256e61847f79e198686f3fdbaa9a6e0a338f7364"
scoped.GROUPS = {
    "": """
        Copy.direct Copy.wrap Copy.report Copy.select Example.changes Example.projected
        Example.selected Example.openStall Example.openForce Example.realHead Example.otherHead
        Example.sameHead Example.plugBoth Example.existsMove Copy.plain waiting Switch.plain
        Changes.plain
    """,
    "propext": """
        Example.finite genInput Example.onlyReport Example.onlyMove Example.beforeStops
    """,
    "propext Quot.sound": """
        Copy.project Copy.full localTransport runCall emitSub Copy.red Copy.ren Copy.sub
        Copy.inst Copy.head Example.tests Example.packed Example.endpoints Example.openFails
        Example.active Example.noActive Example.leaves forced Switch.opened Prepared.ren
        Prepared.masked atSort prepareType SilentArgs.head SilentArgs.inactive unmask genTyped
        waitTyped enable dropUp expose sortOf abstractAt underNew maskTyped genFirst genSecond
        genTypedRun specialize Switch.red Changes.red delayAll
    """,
    "propext Classical.choice Quot.sound": """
        projectBoundary fullBoundary withLoss before constraint oneVariable demand tracePair
        SilentArgs.project SilentArgs.full prepare
    """,
}


def check():
    files = sorted(scoped.FOLDER.glob("*.lean"))
    names = []
    for path in files:
        text = path.read_text()
        sub = "Example." if "namespace Example" in text else ""
        declarations = re.findall(r"^theorem (\S+)", text, re.M)
        if not declarations:
            raise ValueError(f"No audited theorem in {path.name}")
        names.extend(sub + name for name in declarations)
    version = scoped.run("lake", "env", "lean", "--version")
    if not version.startswith("Lean (version 4.33.1,"):
        raise ValueError(version)
    scoped.run("lake", "build", "+" + scoped.ENTRY)

    def inspect(verb):
        lines = ["import " + scoped.ENTRY] + [verb + scoped.PREFIX + n for n in names]
        return scoped.run("lake", "env", "lean", "-j1", "--stdin", source="\n".join(lines) + "\n")

    scoped.verify(names, inspect("#check "), inspect("#print axioms "))
    print(f"Replaying {scoped.ENTRY} and its imports", file=sys.stderr, flush=True)
    scoped.run("lake", "env", "leanchecker", "--fresh", scoped.ENTRY)
    inputs = files + [HERE, Path(scoped.__file__)]
    return {
        "status": "PASS", "revision": scoped.run("git", "rev-parse", "HEAD"),
        "lean": version, "python": sys.version.split()[0], "LEAN_NUM_THREADS": 1,
        "entry": scoped.ENTRY, "scoped_modules": len(files), "kernel": "leanchecker --fresh",
        "public_theorems": len(names), "normalized_check_sha256": scoped.SIGNATURES,
        "exact_axiom_sets": {g or "none": len(t.split()) for g, t in scoped.GROUPS.items()},
        "sha256": {str(f.relative_to(scoped.ROOT)): sha256(f.read_bytes()).hexdigest()
                   for f in inputs},
    }


if __name__ == "__main__":
    print(json.dumps(check(), indent=2, sort_keys=True))
