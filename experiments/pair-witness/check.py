"""Replay the local diagnostic, build all scoped modules, audit and replay their proofs."""
import json
import os
from pathlib import Path
import re
import subprocess
import sys


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
FORMAL = ROOT / 'formal'
AUDIT = HERE / 'Audit.lean'
os.environ['LEAN_NUM_THREADS'] = '2'


def run(*args):
    return subprocess.check_output(args, cwd=FORMAL, text=True)


def main():
    raw = run(sys.executable, str(HERE / 'probe.py'))
    data = json.loads(raw)
    if data['checks'] != 'PASS' or data != json.loads((ROOT / 'results/pair-witness/probe.json').read_text()):
        raise SystemExit('Unexpected probe result. Inspect probe.py output.')
    print('Raw controls and graph agreement PASS. Counterexample search', data['status'], flush=True)

    files = sorted((FORMAL / 'FrontierResearch/PairWitness').glob('*.lean'))
    targets = ['FrontierResearch.PairWitness.' + p.stem for p in files]
    controls = ['FrontierResearch.PairTest', 'FrontierResearch.ComponentTest']
    subprocess.run(['lake', 'build', *('+' + m for m in targets + controls)], cwd=FORMAL, check=True)
    rows = run('lake', 'env', 'lean', str(AUDIT)).splitlines()
    names = re.findall(r'^#print axioms (\S+)$', AUDIT.read_text(), flags=re.M)
    if not names or len(names) != len(set(names)) or len(rows) != len(names):
        raise SystemExit('Malformed audit or unexpected Lean diagnostics')
    allowed = {'propext', 'Classical.choice', 'Quot.sound'}
    for name, row in zip(names, rows, strict=True):
        if row == f"'{name}' does not depend on any axioms":
            continue
        match = re.fullmatch(r"'(.+)' depends on axioms: \[([^\]]+)\]", row)
        if not match or name != match[1] or not set(match[2].split(', ')) <= allowed:
            raise SystemExit('Unexpected axiom or output ' + row)
    print(f'Axiom check PASS ({len(names)} declarations)', flush=True)
    for module in targets:
        subprocess.run(['lake', 'env', 'leanchecker', module], cwd=FORMAL, check=True)
    print(f'Kernel replay PASS ({len(targets)} modules)')


if __name__ == '__main__':
    main()
