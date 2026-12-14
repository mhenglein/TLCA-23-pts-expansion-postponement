import FrontierResearch.NormalReturnChainTyping
import FrontierResearch.NormalReturnChainDevelopment

namespace FrontierResearch.NormalReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A B T L b m n f g a c : Tm S} {s : S}
  {k l : Nat → Bool} {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat}
open SortWitness (NoPi)
open Demand (Uses)

open LambdaInput (Cofinal)

theorem singleOrdinary (x : R P Γ a A) (v : NF a) (t : Fits a A) :
    Ordinary P (A :: Γ) Γ one (single a) where
  map := by
    have d := Subject.sound x
    refine ⟨valid d, ?_⟩
    intro i T l
    cases l with
    | zero => rw [← inst, inst_ren_succ]; exact d
    | succ u => rw [← inst, inst_ren_succ]; exact (valid d).vars u
  nf := by
    rintro (_|i)
    · exact v
    · exact .var
  plain := by
    rintro (_|i) z
    · cases z
    · intro _ _ e; cases e
  fits l e := by
    cases l with
    | zero => rw [← inst, inst_ren_succ]; exact t
    | succ => cases e

theorem chainAdvance (q : Nat) (v : Ordinary P Γ Δ k σ) (d : D P Γ m T) :
    Red (Delay.advance q (tr k σ m)) (tr k σ (Delay.advance q m)) := by
  induction q generalizing m with
  | zero => exact .refl
  | succ q i =>
    exact (Budget.mapRed q (chainDevelop v d)).trans (i (Subject.parallel d (Par.id _).triangle))

theorem chainCover (v : Ordinary P Γ Δ k σ) (d : D P Γ m T) (r : Red (m.sub σ) n) :
    ∃ U, Red m U ∧ Red n (tr k σ U) := by
  obtain ⟨q, p⟩ := Parallel.count r
  exact ⟨_, Budget.later (Nat.zero_le q) m, (Delay.bound p).trans
    ((Budget.mapRed q (start k σ m)).trans (chainAdvance q v d))⟩

/-- Start below an R-sorted product to get ordinary typing for the
    development comparison. The product itself need not start sorted. -/
theorem chainCofinal (x : R P Γ a A) (v : NF a) (h : Fits a A)
    (c : Cofinal P Γ (pi A B)) : Cofinal P Γ (B.inst a) := by
  obtain ⟨_, _, r, y⟩ := c .refl
  obtain ⟨_, B', rfl, l, w⟩ := r.pi_inv
  cases h.normal.frozen l
  obtain ⟨_, g⟩ := codomain y
  apply LambdaInput.Cofinal.back (T := B'.inst a) _ (w.sub (single a))
  intro V d
  obtain ⟨U, z, p⟩ := chainCover (singleOrdinary x v h) (Subject.sound g) d
  obtain ⟨_, _, t, u⟩ := c (.pi .refl (w.trans z))
  obtain ⟨_, _, rfl, e, q⟩ := t.pi_inv
  cases h.normal.frozen e
  obtain ⟨_, j⟩ := codomain u
  obtain ⟨_, s'⟩ := domain u
  exact ⟨_, _, p.trans (reduce one (single a) q), (chainTyped j (chainSingle x h s')).1⟩

/-- This includes the identity at an arrow from one literal sort
    to another, and at arbitrary longer chains. -/
theorem identity (t : Chain L) (x : R P Γ (lam L (var 0)) A)
    (c : Cofinal P Γ (pi A B)) : Cofinal P Γ (B.inst (lam L (var 0))) := by
  obtain ⟨Y, _, r, y, _⟩ := Repair.generation x
  have p := Pair.varInv y .zero
  cases (t.normal.ren Nat.succ).frozen p
  cases (NF.pi t.normal (t.normal.ren Nat.succ)).frozen r
  exact chainCofinal x (.lam t.normal .var) (.first t.normal (by simp [Uses]) t) c

end FrontierResearch.NormalReturn
