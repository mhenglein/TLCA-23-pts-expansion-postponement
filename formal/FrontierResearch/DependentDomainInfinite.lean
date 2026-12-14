import FrontierResearch.DependentDomainLoop

namespace FrontierResearch.DependentDomain.Control
open Tm Regular
open Loop (Term s pow U sigma diag delta plus step call)
open DemandTest (C)
open Delay (P)
open HeadCall (CanType)
open NormalReturn (arr)
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open PairWitness.Stages (combine precompose)
variable {X Y T f a : Term}

theorem pieces (t : CanType P [] (app f a)) : CanType P [] f ∧ CanType P [] a := by
  obtain ⟨_, k⟩ := t
  obtain ⟨_, _, g, h, _⟩ := Pair.appInv k
  exact ⟨⟨_, g⟩, ⟨_, h⟩⟩

theorem added (i : Nat) : CanType P [] (H i) := by
  have y : R P [] U s := Certify.certificate (k := 25) rfl
  have z : R P [U] (Loop.shift (var 0)) (sh U) :=
    Certify.sound (k := 25) (valid (Has.start y)) rfl
  induction i with
  | zero => exact (pieces (pieces ⟨_, seed⟩).1).2
  | succ i t =>
    cases i with
    | zero => exact precompose t z
    | succ => exact precompose t z

/-- Ordinary reduction supplies compatibility. Separate R proofs of
    the constituents suffice for reassembly by joins in ★. -/
theorem sorted (i : Nat) : R P [] (tower i) s := by
  have d := ordinary i
  have b : CanType P [] delta := (pieces (pieces (pieces ⟨_, seed⟩).1).1).2
  have t : CanType P [] (tower i) := by
    apply combine d _ (PairWitness.Stages.constituents (i+1)).1
    cases Uniqueness.view d with
    | app f _ _ =>
      apply combine f _ (added i)
      cases Uniqueness.view f with
      | app g _ _ => exact combine g (PairWitness.Stages.constituents i).1 b
  obtain ⟨_, k⟩ := t
  obtain ⟨_, w⟩ := ProductHead.someSort k d
  exact w

def levels (X : Term) := ∃ i, X = tower i

theorem available : RangeOk P [] levels := by
  rintro _ ⟨i, rfl⟩
  exact .typ (.functional Reflection.oneSort.1)
    (.inr ⟨_, _, unfoldTower i, _, rfl⟩) (sorted i)

/-- An arbitrary number of applications can continue through this
    assignment. The argument can have no matching exact assignment
    at the requested type. -/
theorem endpoint (i : Nat) : endpoints P [] (tower i) := ⟨_, available, _, rfl⟩

def depth : Term → Nat
  | pi _ B => depth B + 1
  | _ => 0

theorem depthRen (T : Term) (ρ : Nat → Nat) : depth (T.ren ρ) = depth T := by
  induction T generalizing ρ with
  | pi _ _ _ j => simp only [ren, depth, j]
  | _ => rfl

theorem monotone (r : Red X Y) : depth X ≤ depth Y := by
  induction X generalizing Y with
  | pi _ _ _ j =>
    obtain ⟨_, _, rfl, _, c⟩ := r.pi_inv
    exact Nat.succ_le_succ (j c)
  | _ => exact Nat.zero_le _

theorem deep (i k : Nat) : ∃ V, Red (tower i) V ∧ k ≤ depth V := by
  induction k generalizing i with
  | zero => exact ⟨_, .refl, Nat.zero_le _⟩
  | succ k j =>
    obtain ⟨_, g, n⟩ := j (i+1)
    refine ⟨_, (unfoldTower i).trans (.pi .refl (g.ren Nat.succ)), ?_⟩
    rw [depth, depthRen]
    exact Nat.succ_le_succ n

theorem noNormal (i : Nat) : FailedReturn.NoNormal (tower i) := by
  intro V r n
  obtain ⟨_, g, k⟩ := deep i (depth V + 1)
  have t := monotone (n.down ((Conv.red g).symm.trans (.red r)))
  exact (Nat.not_succ_le_self _) (Nat.le_trans k t)

end FrontierResearch.DependentDomain.Control
