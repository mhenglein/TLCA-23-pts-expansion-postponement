"""Build one or all TLCA 23 papers, one process at a time."""
import argparse
import os
from pathlib import Path
import subprocess
import tempfile

SOURCE = Path(__file__).resolve().parent
PDF = SOURCE.parent / "output" / "pdf"


def build(name: str) -> None:
    with tempfile.TemporaryDirectory(prefix="TLCA-23-paper-") as tmp:
        print(f"Compiling {name}.tex", flush=True)
        subprocess.run(
            ["tectonic", "--keep-logs", "--reruns", "1", "--outdir", tmp, f"{name}.tex"],
            cwd=SOURCE, check=True, timeout=120,
            env={**os.environ, "RAYON_NUM_THREADS": "1", "SOURCE_DATE_EPOCH": "1797120000"},
        )
        log = (Path(tmp) / f"{name}.log").read_text(encoding="utf-8", errors="replace")
        errors = [line for line in log.splitlines()
                  if any(tag in line for tag in ("Overfull", "Missing character", "Warning:"))]
        if errors:
            raise SystemExit(f"{name}.tex\n" + "\n".join(errors))
        compiled = (Path(tmp) / f"{name}.pdf").read_bytes()
        PDF.mkdir(parents=True, exist_ok=True)
        target = PDF / f"{name}.pdf"
        if not target.exists() or target.read_bytes() != compiled:
            target.write_bytes(compiled)


if __name__ == "__main__":
    choices = sorted(p.stem for p in SOURCE.glob("*.tex"))
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("paper", nargs="?", choices=choices)
    paper = parser.parse_args().paper
    for name in [paper] if paper else choices:
        build(name)
