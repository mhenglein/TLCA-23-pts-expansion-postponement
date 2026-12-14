import FrontierResearch.SortInputsTyping

namespace FrontierResearch.SortInputs
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open NormalReturn (tr up marked start notLambda)
open SortWitness (NoPi)
open Demand (Uses)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p s t : S}
  {A B L Y T U E f g b c a d m n z w : Tm S} {σ : Nat → Tm S} {i j : Nat} {k l : Nat → Bool}

open Uniqueness (view)

/-- Ordinary typing is used only to compare developments. Substitution
    here is the usual simultaneous substitution, before any calls. -/
structure Ordinary (P : Spec S) (Γ Δ : List (Tm S)) (k : Nat → Bool)
    (σ : Nat → Tm S) : Prop where
  map : MapTo P .ordinary Γ Δ σ
  nf : ∀ i, NF (σ i)
  plain : ∀ i, k i = false → NonLam (σ i)
  fits : ∀ {i A}, Lookup Γ i A → k i = true → Fits (σ i) (A.sub σ)

theorem Ordinary.upward (v : Ordinary P Γ Δ k σ) (d : D P Γ A (sort s)) :
    Ordinary P (A :: Γ) (A.sub σ :: Δ) (up k) (lift σ) where
  map := Regular.extend v.map (transport d v.map)
  nf := by
    rintro (_|i)
    · exact .var
    · exact (v.nf i).ren _
  plain := by
    rintro (_|i) z
    · intro _ _ e; cases e
    · exact NonLam.ren (v.plain i z) _
  fits h e := by
    cases h with
    | zero => cases e
    | succ h =>
      rw [sub_ren_succ]
      exact (v.fits h e).up

theorem nonlamArg (w : Conv (pi (A.sub σ) B) (pi (sort p) Y))
    (v : Ordinary P Γ Δ k σ) (y : D P Γ a A) : NonLam (tr k σ a) := by
  have n : NoPi (sort p) := fun t => by cases t.fromSort
  have r : NoPi (A.sub σ) := SortWitness.transferPi n (Uniqueness.piParts w).1.symm
  intro _ _ eq
  exact notLambda r (Subject.reduction (transport y v.map) (start k σ a)) eq

theorem backwards (c : Conv (B.inst a) T) (w : Conv (B.sub (lift σ)) Y) :
    Conv (T.sub σ) (Y.inst (a.sub σ)) := by
  apply (convSub c.symm σ).trans
  rw [sub_inst]
  exact convSub w _

theorem spine (v : Ordinary P Γ Δ k σ) (d : D P Γ m T) (h : marked k m = true) :
    ∃ U, Fits (tr k σ m) U ∧ Conv (T.sub σ) U := by
  induction m generalizing T with
  | var i =>
    cases view d with
    | varAt l c => exact ⟨_, v.fits l h, convSub c.symm σ⟩
  | app f a i _ =>
    cases view d with
    | @app _ _ L E _ x y c =>
      obtain ⟨_, t, w⟩ := i x h
      have kf : marked k f = true := h
      have z := Subject.reduction (transport d v.map) (start k σ (app f a))
      rw [tr, kf] at z ⊢
      rcases t.left with n | ⟨_, _, _, _, _, e, rfl, g, r⟩ | ⟨_, _, _, _, _, rfl, _, _, u⟩
      · rw [LastCall.plain n]
        exact ⟨_, .still (by intro _ _ eq; cases eq) _, .red .refl⟩
      · rw [e]
        exact ⟨_, .row (g.inst (nonlamArg w v y)) (r.sub _),
          backwards c (Uniqueness.piParts w).2⟩
      · have b := backwards c (Uniqueness.piParts w).2
        rw [inst_ren_succ] at b
        exact ⟨_, .row (u.bound z b) u.row, b⟩
  | _ => cases h

theorem split (v : Ordinary P Γ Δ k σ) (x : D P Γ f (pi A B))
    (y : D P Γ a A) (h : marked k f = true) (e : tr k σ f = lam L b) :
    (¬ Uses 0 b) ∨ NonLam (tr k σ a) := by
  obtain ⟨_, t, w⟩ := spine v x h
  rw [e] at t
  rcases t.left with n | ⟨_, _, _, _, _, _, rfl, _⟩ | ⟨_, _, _, _, j, _, _, u, _⟩
  · exact (n rfl).elim
  · exact .inr (nonlamArg w v y)
  · cases j; exact .inl u

end FrontierResearch.SortInputs
