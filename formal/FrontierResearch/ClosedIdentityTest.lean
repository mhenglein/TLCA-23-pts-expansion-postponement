import FrontierResearch.ClosedIdentityProjection

namespace FrontierResearch.OneEntry.Identity
open Tm Label Regular ExtraArgument.Fixed
open HeadCall (CanType Recover)
open Erasing (One)
open PairWitness (up hide box)
universe u

/-- Restrict even the annotations of the two lambdas. The square
    premises are about P, before adding the one new rule. -/
def Restricted := ∀ {A B C W}, Square A B C W →
  R Q [] (call (pi A B) (pi A C)) (result (pi A B) (pi A C)) →
  Recover Q [] (after (pi A B))

def ExactStep := ∀ {X Y T}, R Q [] (call X Y) T → CanType Q [] (after X)

theorem restricted (t : Test) : Restricted := fun _ h => t h

theorem typed {A B C W} (d : Square A B C W) :
    R Q [] (call (pi A B) (pi A C)) (result (pi A B) (pi A C)) :=
  start (extend d.first) (extend d.second) d.conv

private theorem renameStep {U V : T} (h : One U V) (ρ : Nat → Nat) :
    One (U.ren ρ) (V.ren ρ) := by
  induction h generalizing ρ with
  | beta => rw [ren_inst]; exact .beta
  | funPos _ i => exact .funPos (i _)
  | arg _ i => exact .arg (i _)
  | ann _ i => exact .ann (i _)
  | body _ i => exact .body (i _)
  | dom _ i => exact .dom (i _)
  | cod _ i => exact .cod (i _)

/-- Reopen only the packed inputs used in the fixed fork. We do not
    assume conservativity of the extra rule on arbitrary P subjects. -/
theorem sufficient (t : Restricted) : PairWitness.Test Θ e q r := by
  intro Γ A m x I v u j
  have l : One (hide e A m x) (box e (m.inst x)) := by
    rw [← PairWitness.openBox]
    exact .beta
  have k : One (box e I) (box e (m.inst x)) := .cod (renameStep j Nat.succ)
  obtain ⟨D,B,C,W,f,g,i,n⟩ := packSteps Γ l k
  have a₁ := loose u
  have b₁ := strict v
  rw [f] at a₁
  rw [g] at b₁
  have d : Square D B C W := ⟨a₁,b₁,i,n⟩
  have y := extract (t d (typed d))
  rw [← f] at y
  exact (PairWitness.exactTest gate v u (PairWitness.join e A j.red)).mpr (unpackQ (valid u) y)

theorem necessary (ep : ∀ (I : Type u) (H : Spec I), EP H) : ExactStep := by
  intro X Y T d
  have u := Subject.reduction (Subject.sound d) (step X Y).red
  have h := HeadCall.universal.{0}.mpr (HeadCall.universal.mp ep)
  obtain ⟨_,_,w⟩ := Repair.drop (h _ _ _ _ _ u)
  exact ⟨_,w⟩

theorem forget (t : ExactStep) : Test := fun h => ⟨_,.refl,t h⟩

theorem criterion : (∀ (I : Type u) (H : Spec I), EP H) ↔ Test :=
  ⟨fun ep => forget (necessary ep),fun t => PairWitness.fixed.mpr (sufficient (restricted t))⟩

theorem restrictedCriterion : (∀ (I : Type u) (H : Spec I), EP H) ↔ Restricted :=
  ⟨fun ep => restricted (criterion.mp ep),fun t => PairWitness.fixed.mpr (sufficient t)⟩

theorem exactCriterion : (∀ (I : Type u) (H : Spec I), EP H) ↔ ExactStep :=
  ⟨necessary,fun t => criterion.mpr (forget t)⟩

end FrontierResearch.OneEntry.Identity
