import FrontierResearch.PairWitness.Terminal
import FrontierResearch.DemandTest

namespace FrontierResearch.PairWitness.Stages
open Tm Regular
open HeadCall (CanType)
open Loop (Term s arr pow)
open DemandTest (C H)
open Delay (P)
universe u
variable {S : Type u} {Q : Spec S} {Γ : List (Tm S)} {A b y T f a : Tm S}

/-- Replace a lambda by λx:A. (λz:A.b) y, where y may use x and
    has exactly the shifted A. The introduction proof supplies both
    required sortings, whatever reductions followed that introduction. -/
theorem precompose (t : CanType Q Γ (lam A b)) (d : R Q (A :: Γ) y (up A)) :
    CanType Q Γ (lam A (app (up (lam A b)) y)) := by
  obtain ⟨_, k⟩ := t
  obtain ⟨_, _, _, body, prod⟩ := Repair.generation k
  obtain ⟨_, _, v, w, rule⟩ := Pair.form prod
  have l := Has.app (.wk (.abs body prod) v) d
  have h := instantiate (Regular.below w v) d
  exact ⟨_, .abs l (.prod v h rule)⟩

theorem combine {Γ : List Term} {f a T : Term} (d : D P Γ (app f a) T) (x : CanType P Γ f) (y : CanType P Γ a) :
    CanType P Γ (app f a) := by
  obtain ⟨_, p⟩ := x
  obtain ⟨_, q⟩ := y
  cases Uniqueness.view d with
  | app h k _ =>
    obtain ⟨_, _, l, c⟩ := SortPaths.commonDomain h (Subject.sound p)
    have z := Uniqueness.unique Reflection.oneSort.1 k (Subject.sound q)
    obtain ⟨_, v, r⟩ := ((Conv.red c).symm.trans z).join
    exact ⟨_, .app (.reduce rfl p (l.trans (.pi v .refl))) (.reduce rfl q r)⟩

private theorem parts {m n : Tm S} (t : CanType Q Γ (app m n)) :
    CanType Q Γ m ∧ CanType Q Γ n := by
  obtain ⟨_, k⟩ := t
  obtain ⟨_, _, g, h, _⟩ := Pair.appInv k
  exact ⟨⟨_, g⟩, ⟨_, h⟩⟩

private theorem seed : CanType P [] (Loop.call Loop.lemmaH Loop.proofH) :=
  ⟨_, Certify.typed⟩

private theorem plusArg :
    R P [pow Loop.U] (Loop.plus (var 0)) (up (pow Loop.U)) := by
  have k : R P [] (pow Loop.U) s := Certify.certificate (k := 25) rfl
  exact Certify.sound (k := 25) (valid (Has.start k)) rfl

private theorem shiftArg : R P [Loop.U] (Loop.shift (var 0)) (up Loop.U) := by
  have k : R P [] Loop.U s := Certify.certificate (k := 25) rfl
  exact Certify.sound (k := 25) (valid (Has.start k)) rfl

theorem constituents (i : Nat) : CanType P [] (C i) ∧ CanType P [] (H i) := by
  induction i with
  | zero => exact ⟨(parts (parts (parts seed).1).1).1, (parts (parts seed).1).2⟩
  | succ i ih =>
    cases i with
    | zero => exact ⟨precompose ih.1 plusArg, precompose ih.2 shiftArg⟩
    | succ j => exact ⟨precompose ih.1 plusArg, precompose ih.2 shiftArg⟩

theorem ordinary (i : Nat) : D P [] (DemandTest.W i) s := by
  induction i with
  | zero => exact Subject.sound Certify.typed
  | succ i ih =>
    have k := Subject.reduction ih (DemandTest.loop.2.2 i).red
    obtain ⟨_, p⟩ := domain k
    obtain ⟨_, q⟩ := domain p
    obtain ⟨_, z⟩ := domain q
    exact z

theorem typed (i : Nat) : R P [] (DemandTest.W i) s := by
  have d := ordinary i
  have b : CanType P [] Loop.delta := (parts (parts (parts seed).1).1).2
  have t : CanType P [] (DemandTest.W i) := by
    apply combine d _ (constituents (i+1)).1
    cases Uniqueness.view d with
    | app f _ _ =>
      apply combine f _ (constituents i).2
      cases Uniqueness.view f with
      | app g _ _ => exact combine g (constituents i).1 b
  obtain ⟨_, k⟩ := t
  obtain ⟨_, w⟩ := ProductHead.someSort k d
  exact w

end FrontierResearch.PairWitness.Stages
