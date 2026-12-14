#!/usr/bin/env bash
# Fresh standalone replay; requires Python 3 and the pinned Lean on PATH.
set -euo pipefail
exec python3 - "$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)" <<'PY'
from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
import tempfile
import time

here = Path(sys.argv[1])
root = here.parent.parent
formal = root / "formal"
target = "ReflectionBoundary"
new_modules = {"Recovery", "Examples", "ReflectionBoundary"}
expected = "4.33.1"
pin = (formal / "lean-toolchain").read_text().strip().split(":")[-1].lstrip("v")
if pin != expected:
    raise SystemExit(f"Expected repository pin {expected}, found {pin}")
env = dict(os.environ, LEAN_NUM_THREADS="1")
env.pop("LEAN_SYSROOT", None)
env.pop("LEAN_PATH", None)


def run(args, *, cwd=formal, stdin=None, show=True):
    process = subprocess.run(
        args, cwd=cwd, env=env, input=stdin, text=True,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600,
    )
    if process.stdout and (show or process.returncode):
        print(process.stdout.rstrip(), flush=True)
    if process.returncode:
        raise SystemExit(process.returncode)
    return process.stdout


version = run(["lean", "--version"])
if f"version {expected}," not in version:
    raise SystemExit(f"Expected Lean {expected}")
sysroot = Path(run(["lean", "--print-prefix"], show=False).strip())
lean = str(sysroot / "bin" / "lean")
checker = str(sysroot / "bin" / "leanchecker")
env["PATH"] = str(sysroot / "bin") + os.pathsep + env.get("PATH", "")
print("Revision", run(["git", "rev-parse", "HEAD"], cwd=root, show=False).strip())

# Snapshot sources before compiling. Each run uses an empty temporary library;
# no .lake outputs or pre-existing supplement oleans can satisfy an import.
sources = {}
order = []


def visit(module):
    if module in sources:
        return
    relative = Path(module.replace(".", "/") + ".lean")
    if module in new_modules:
        path = here / relative
    elif module == "FrontierResearch.CloudPilot23":
        path = here.parent / "CloudPilot23.lean"
    else:
        path = formal / relative
    if not path.is_file():
        if module.split(".")[0] in {"Init", "Lean", "Std", "Lake"}:
            return
        raise SystemExit(f"Missing source for {module}: {path}")
    data = path.read_bytes()
    sources[module] = (path, relative, data)
    for dependency in re.findall(
        r"^(?:public +)?import +([A-Za-z_][A-Za-z0-9_.]*)",
        data.decode(), re.MULTILINE,
    ):
        visit(dependency)
    order.append(module)


visit(target)
if not new_modules <= sources.keys():
    raise SystemExit(f"{target} must transitively import all new modules")
audit = here / "Audit.lean"
reader = root / "scripts" / "ReplayImports.lean"
audit_data = audit.read_bytes()
reader_data = reader.read_bytes()
for path, data in [(here / "replay.sh", (here / "replay.sh").read_bytes()),
                   (audit, audit_data), (reader, reader_data)]:
    print("input", path.relative_to(root), hashlib.sha256(data).hexdigest(), flush=True)

start = time.monotonic()
with tempfile.TemporaryDirectory(prefix="tlca-sort-recovery-") as directory:
    build = Path(directory)
    env["LEAN_PATH"] = str(build)
    for module in order:
        path, relative, data = sources[module]
        staged = build / relative
        staged.parent.mkdir(parents=True, exist_ok=True)
        staged.write_bytes(data)
        output = staged.with_suffix(".olean")
        print("building", module, hashlib.sha256(data).hexdigest(), flush=True)
        run([lean, "-j1", "-R", str(build), "-o", str(output), str(staged)], cwd=build)
    print(f"Compiled {len(order)} project modules", flush=True)

    # Match leanchecker --fresh's actual import closure, not a name prefix.
    staged_reader = build / "ReplayImports.lean"
    staged_reader.write_bytes(reader_data)
    header = run([lean, "-j1", "--run", str(staged_reader), target],
                 cwd=build, show=False)
    imported = set(re.findall(r"^imported (.+)$", header, re.MULTILINE))
    missing = set(order) - imported
    if missing:
        raise SystemExit(f"Fresh replay would miss modules: {sorted(missing)}")
    print(f"Compiled import header covers all {len(order)} project modules", flush=True)

    run([lean, "-j1", "--stdin"], cwd=build, stdin=audit_data.decode())
    run([checker, "--fresh", "-v", target], cwd=build)
    print(f"PASS: clean compilation, complete axiom audit, and fresh kernel replay "
          f"({time.monotonic() - start:.2f}s)", flush=True)
PY
