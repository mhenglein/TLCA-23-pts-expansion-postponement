import FrontierResearch.PairWitness.Stages
import FrontierResearch.PairWitness.Lift

namespace FrontierResearch.PairWitness.Stages
open Tm Regular TwinStream
open Guard (changeSort)
universe u
variable {S : Type u} {Q : Spec S} {e q r : S} {X Y V : Tm S}

def stage (e : S) (i : Nat) := changeSort (fun _ => e) (DemandTest.W i)
def nextFrame (e : S) (i : Nat) := changeSort (fun _ => e) (Loop.frame (DemandTest.W (i+1)))

theorem unfoldStage (e : S) (i : Nat) : Red (stage e i) (nextFrame e i) :=
  Guard.reduces (fun _ => e) (DemandTest.loop.2.2 i).red

private theorem monotone (d : Red X Y) : depth X ≤ depth Y := by
  induction X generalizing Y with
  | pi A B i j =>
    obtain ⟨_, _, rfl, x, y⟩ := d.pi_inv
    exact Nat.succ_le_succ (Nat.add_le_add (i x) (j y))
  | _ => exact Nat.zero_le _

/-- Three domain edges of the exposed product reach the next stage. -/
theorem unbounded (e : S) (n i : Nat) : ∃ Y, Red (stage e i) Y ∧ n ≤ depth Y := by
  induction n generalizing i with
  | zero => exact ⟨_, .refl, Nat.zero_le _⟩
  | succ n ih =>
    obtain ⟨_, l, u⟩ := ih (i+1)
    have d := unfoldStage e i
    refine ⟨_, d.trans (.pi (.pi (.pi l .refl) .refl) .refl), ?_⟩
    simp only [depth]
    omega

/-- Every reduct has a further reduct with strictly more product nodes
    visible from the root. This precludes even a weak normal form. -/
theorem grows {i} (h : Red (stage e i) X) : ∃ Y, Red X Y ∧ depth X < depth Y := by
  obtain ⟨_, d, n⟩ := unbounded e (depth X + 1) i
  obtain ⟨_, a, b⟩ := ((Conv.red h).symm.trans (.red d)).join
  exact ⟨_, a, Nat.le_trans n (monotone b)⟩

private theorem frame {X : Loop.Term} (x : R Delay.P [] X Loop.s) :
    R Delay.P [] (Loop.frame X) Loop.s := by
  have z : R Delay.P [] Loop.s Loop.s := .ax trivial
  have f : R Delay.P [] (Loop.arr X X) Loop.s := .prod x (.wk x x) trivial
  have t : R Delay.P [] (Loop.pow (Loop.arr X X)) Loop.s := .prod f (.wk z f) trivial
  have k := Has.abs (.start x) f
  exact .prod t (.app (B := Loop.s) (.start t) (.wk k t)) trivial

variable (g : Gate Q e q r)
include g

theorem sorted (i : Nat) : R Q [] (stage e i) (sort e) :=
  FiniteTable.translate (Q := Q) (fun _ => e) (fun _ => g.base) (fun _ => g.self) (typed i)

theorem otherSort (i : Nat) : R Q [] (nextFrame e i) (sort q) := by
  obtain ⟨_, _, l, h, _⟩ := Pair.form (frame (typed (i+1)))
  have a := FiniteTable.translate (Q := Q) (fun _ => e) (fun _ => g.base) (fun _ => g.self) l
  have b := FiniteTable.translate (Q := Q) (fun _ => e) (fun _ => g.base) (fun _ => g.self) h
  exact .prod a b g.other

/-- The entire indexed family passes the terminal-sort test against
    *any* R-sorted compatible V. The stage itself can never have sort q. -/
theorem escape (i : Nat) (v : R Q [] V (sort q)) (c : Conv V (stage e i)) :
    (¬ D Q [] (stage e i) (sort q)) ∧
    Answer Q (outer e r [] V) (W e r V) (up (stage e i)) :=
  ⟨fun h => notApp g h, (exactTest g v (sorted g i) c).mpr
    ⟨_, unfoldStage e i, otherSort g i⟩⟩

end FrontierResearch.PairWitness.Stages
