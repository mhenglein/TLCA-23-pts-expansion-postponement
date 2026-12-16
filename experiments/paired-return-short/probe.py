"""Targeted Lean stdin test for the short lambda. No changes to the original proof."""

from pathlib import Path
import hashlib
import os
import re
import subprocess
import sys
import tempfile
from unittest.mock import patch

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "paired-return-independent"))
import positive
import replay
from syntax import lean_syntax


def control():
    """Ask the original generator to type a *use* of d α without abstracting it.

    Add the original closed seed as an unused outer domain to
    Π k:(Π L. B → e). Π d:Cᵀ. Π l:Hᵀ. k α (d α)
    The generator trims unused older variables. Thus its subproof for d α
    works under just d,l. Lean checks its full statement again below.
    """
    syntax = lean_syntax()
    rhs = {line.split()[1]: line.split(" := ")[1] for line in syntax.splitlines()}

    def split(name, op):
        while " " not in rhs[name]:
            name = rhs[name]
        tag, first, last = rhs[name].split(" ", 2)
        assert tag == op
        return first, last

    head, tail = "seedT", "declC"
    args, domains = [], []
    for _ in range(6):
        head, arg = split(head, "app")
        args.insert(0, arg)
        domain, tail = split(tail, "pi")
        domains.append(domain)
    assert head == "progC" and tail == rhs["codC"]
    call, use = "(var 1)", "(var 2)"
    for arg in args:
        call, use = f"(app {call} {arg})", f"(app {use} {arg})"
    k = "(pi codC e)"
    for domain in reversed(domains):
        k = f"(pi {domain} {k})"
    extra = (f"def bare : Ty := {call}\n"
             f"def probe : Ty := pi seedClosed (pi {k} (pi declC (pi declH (app {use} bare))))\n")
    # Only the choice of the generator's input changes. Keep seedClosed
    # in Lean and give the auxiliary control its own name.
    feed = (syntax + extra).replace("seedClosed", "originalSeed")
    feed = feed.replace("def probe :", "def seedClosed :")
    with patch.object(positive, "lean_syntax", return_value=feed):
        generated = positive.positive().replace("seedClosed", "probe")
    generated = generated.replace("originalSeed", "seedClosed")
    generated = generated.replace("theorem checked :", "theorem controlChecked :")
    generated = generated.replace("SeedProof.checked", "SeedProof.controlChecked")
    generated = generated.replace("theorem typedSeed :", "theorem controlD :")
    (bare,) = re.findall(r"theorem (\w+) : Good \w+ bare \w+ :=", generated)
    return extra + generated + TEST.replace("BARE_PROOF", bare)


TEST = r"""
def short := lam declC (lam declH bare)

theorem bareEq :
    bare = six (var 1) bigD bigD1 progH (var 0) (bump progC) (bump (var 1)) := by
  have c : sh progC = progC := stillClosed progC (by rfl)
  unfold bump wrap
  rw [c, c]
  rfl

theorem barePath : Track 1 declC bare (frames 0) := by
  have a : Six 1 declC (var 1) codC :=
    ⟨leftDomain1,leftDomain2,leftDomain3,leftDomain4,leftDomain5,leftDomain6,.start⟩
  rw [bareEq]
  exact a.run leftRead bigD bigD1 progH (var 0) (bump progC) (bump (var 1))

theorem bareR : ∃ W, R P [declH, declC] bare W := by
  obtain ⟨_, k⟩ := domain SeedProof.controlChecked
  obtain ⟨_, d⟩ := codomain k
  obtain ⟨_, l⟩ := codomain d
  exact ⟨_, SeedProof.BARE_PROOF [] (valid l)⟩

theorem shortD : D P [] short counter := by
  obtain ⟨_, k⟩ := domain controlD
  have sorted : D P [] counter e := Subject.reduction k reaches
  obtain ⟨_, d⟩ := codomain sorted
  obtain ⟨_, f⟩ := codomain d
  obtain ⟨_, b⟩ := bareR
  obtain ⟨_, t⟩ := relax b
  have h : Sup [declH, declC] 1 declC := by
    have z : Red declC (sh (sh declC)) := by
      rw [stillClosed declC (by rfl), stillClosed declC (by rfl)]
      exact .refl
    exact ⟨_, .succ .zero, z⟩
  have p := assignment barePath h .refl t
  exact .abs (.abs (.conv rfl (Subject.sound b) f (.symm (.red p))) d) sorted

theorem shortNegative (r : Red short m) : ¬ R P [] m T := by
  intro t
  obtain ⟨X,u,rfl,s,v⟩ := Root.fromLam r
  obtain ⟨W,_,_,b,p⟩ := Repair.generation t
  have h : Sup [X] 0 declC := by
    have z : Red (sh declC) (sh X) := s.ren _
    rw [stillClosed declC (by rfl)] at z
    exact ⟨_, .zero, z⟩
  have path : Track 0 declC (lam declH bare) (pi declH (frames 0)) := by
    apply Track.abs
    rw [stillClosed declC (by rfl)]
    exact barePath
  obtain ⟨_, tr⟩ := relax b
  exact negative (m := pi X W) (.pi s (assignment path h v tr)) p

theorem shortResult :
    D P [] short counter ∧ ∀ m T, Red short m → ¬ Final P [] m T := by
  refine ⟨shortD, ?_⟩
  rintro m T r (p | ⟨_,_,p,_,_⟩) <;> exact shortNegative r p

#check bareR
#check shortNegative
#check shortResult
#print axioms bareR
#print axioms shortNegative
#print axioms shortResult
end FrontierResearch.Paired
"""


if __name__ == "__main__":
    src = (replay.negative() + control()).encode()
    print("Lean stdin", len(src), hashlib.sha256(src).hexdigest(), flush=True)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    with tempfile.TemporaryDirectory() as tmp:
        env["LEAN_PATH"] = tmp
        subprocess.run(["lean", "--version"], cwd=replay.FORMAL, env=env, check=True)
        replay.rebuild(Path(tmp), env)
        cmd = ["lean", "-j1", "-DElab.async=false", "-DwarningAsError=true", "--stdin"]
        result = subprocess.run(cmd, cwd=replay.FORMAL, env=env, input=src, stdout=subprocess.PIPE)
    output = result.stdout.decode()
    print(output, end="")
    result.check_returncode()
    for name in ["bareR", "shortNegative", "shortResult"]:
        if f"'FrontierResearch.Paired.{name}' depends on axioms: [propext, Quot.sound]" not in output:
            raise RuntimeError(f"Check axiom report for {name}")
