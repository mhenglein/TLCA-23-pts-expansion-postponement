import FrontierResearch.ClosedReturnRounds

namespace FrontierResearch.ClosedReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open LambdaInput (Cofinal)
open NormalTelescope (prod feed skip dummy system)
open NormalReturn (arr)

open DependentTransport (Hit)
open SupplyReturn (Allowed Dependent)
open Delay (advance)

def Miss (P : Spec S) (e : S) (L b a : Tm S) :=
  Data P e L b a ∧ ¬ Cofinal P [] (app (lam L b) a)

theorem Miss.hit (h : Miss P e L b a) : Hit P [] (Tm.single a) b := by
  obtain ⟨u, k⟩ := h
  have z : Tel P [L] := .cons .nil u.parts.1 u.domain
  have d : Supply P [L] [] (Tm.single a) := by
    refine ⟨valid u.input, fun _ _ => SupplyReturn.singleNF u.right _, ?_⟩
    intro i T l
    cases l with
    | zero => rw [← inst, inst_ren_succ]; exact ⟨_, u.input, .red .refl⟩
    | succ l => cases l
  have g : DependentTransport.Complete P [L] [] (Tm.single a) := by
    intro i T l
    cases l with
    | zero => rw [← inst, inst_ren_succ]; exact ⟨_, _, .refl, u.parts.1, u.domain⟩
    | succ l => cases l
  apply Classical.byContradiction
  intro no
  obtain ⟨_, t, n, w⟩ := (DependentTransport.normalize (Subject.sound u.parts.2.2)
    ⟨d, g, d.ordinary z⟩ no).sorted
  exact k (cofinal ⟨_, _, .trans .beta t, n, w⟩)

/-- Restrictions on both closed operands and on the actual call
    in the body. Loss is measured by a finite development index. -/
structure Failure (P : Spec S) (e : S) (L b a : Tm S) : Prop extends Data P e L b a where
  lambda : ∃ A c, a = lam A c
  noLeft : ¬ Allowed (lam L b) (arr L (sort e))
  noRight : ¬ Allowed a L
  dependent : Dependent L
  active : Demand.Uses 0 b
  inner : Hit P [] (Tm.single a) b
  early : ∀ k, k ≤ 2 → R P [] (advance k (app (lam L b) a)) (sort e)
  loss : ∃ k, 3 ≤ k ∧ Lost P [] (advance k (app (lam L b) a))

theorem Miss.failure (r : Rules P e) (h : Miss P e L b a) : Failure P e L b a := by
  have u := h.1
  have w : ¬ Allowed a L := fun t => h.2 (cofinal (u.rightNormal t))
  refine ⟨u, ?_, fun t => h.2 (cofinal (u.leftNormal r t)), w, ?_, ?_, h.hit, u.early,
    u.late h.2⟩
  · exact Classical.byContradiction (fun n => w (.nonLam (fun eq => n ⟨_, _, eq⟩) _))
  · rcases SupplyReturn.splitType u.parts.1 with ⟨_, p⟩ | p
    · exact (w ⟨_, .red .refl, .inr (.inr ⟨_, p⟩)⟩).elim
    · exact p
  · exact Classical.byContradiction (fun n =>
      h.2 (cofinal ⟨_, _, .beta, SupplyReturn.noCall u.parts.2.1 n u.right, u.twice.1⟩))

theorem Failure.miss (h : Failure P e L b a) : Miss P e L b a := by
  refine ⟨h.toData, ?_⟩
  intro x
  obtain ⟨k, _, q⟩ := h.loss
  obtain ⟨_, _, l, w⟩ := x (Budget.later (Nat.zero_le k) _)
  exact q l _ w

theorem Failure.refutes (h : Failure P e L b a) : ¬ EP P := by
  intro t
  obtain ⟨_, _, eq⟩ := h.lambda
  subst a
  have u := h.toData
  exact h.miss.2 (ofEP t u.domain u.input u.parts.1 u.right u.fn u.left)


end FrontierResearch.ClosedReturn
