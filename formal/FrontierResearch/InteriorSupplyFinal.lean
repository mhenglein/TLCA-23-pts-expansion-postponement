import FrontierResearch.InteriorSupplyCross

namespace FrontierResearch.InteriorSupply
open Tm Regular
open NormalTelescope (Tel prod seven Blocks wrap)
open NormalReturn (arr)
open HeadCall (CanType Recover)
open ExtraArgument.Fixed (NF)
open FreshApplied (Fresh)
open ActualIdentity (ident Crossing old body hvar useAt)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e t : S}
  {A C L X Y T V W I E : Tm S} {u v a b c d g h n w x z : Tm S} {σ : Nat → Tm S}
  {j k l lo : Nat}

def Detail (P : Spec S) (e : S) (lo : Nat) :=
  ∃ Z Γ σ X V, Tel P Z ∧ Blocks P Z Γ σ ∧ lo < Γ.length ∧ 2 ≤ Γ.length ∧
    R P Z (seven e) (sort e) ∧ (seven e).sub σ = seven e ∧
    let Y := prod Z (seven e)
    let A := old Z (seven e)
    let W := wrap e (useAt Z Γ σ (hvar Γ))
    let C := body e Z Γ σ (seven e) (hvar Γ)
    ActualIdentity.Route (fun t => R P [] t (sort e)) Z.length A (arr Y Y) ∧
    Red A X ∧ Crossing P e Y C X V ∧ (∃ Δ A Ξ, Z = Δ ++ A :: Ξ ∧ Frontier P e Γ Δ Ξ σ A X V) ∧ NF W ∧
    CanType P (Γ ++ [Y, X]) W ∧
    (∀ {T}, Red V T → ¬ Recover P (Γ ++ [Y, T]) W) ∧
    ¬ Recover P (Γ ++ [Y]) (wrap e (useAt Z Γ σ (ident Y)))

theorem detail (w : Fresh P e) :
    ActualIdentity.Exact P e lo ↔ Detail P e lo := by
  constructor
  · rintro ⟨_, _, _, _, _, z, d, l, j, x, u, t, k, v, n, a, b, g⟩
    exact ⟨_, _, _, _, _, z, d, l, j, x, u, t, k, v, cross w z x d j k v a (b .refl), n, a, b, g⟩
  · rintro ⟨_, _, _, _, _, z, d, l, j, x, u, t, k, v, _, n, g⟩
    exact ⟨_, _, _, _, _, z, d, l, j, x, u, t, k, v, n, g⟩

theorem universal (lo : Nat) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Detail NormalTelescope.system none lo :=
  (ActualIdentity.exactUniversal lo).trans (detail FreshApplied.omega)

theorem star (lo : Nat) : ¬ EP Delay.P ↔ Detail Delay.P () lo :=
  (ActualIdentity.exactSingle lo).trans (detail FreshApplied.star)

/-- The negative direction needs just a surviving redex. -/
theorem Survives.notEP (h : Survives P Γ Δ σ E A L c) : ¬ EP P := by
  obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _, x, k, _⟩, _⟩ := h
  intro ep
  obtain ⟨_, _, z⟩ := Repair.drop (ep _ _ _ (Subject.reduction (Subject.sound x) .beta))
  exact k ⟨_, .refl, _, z⟩

def Test (P : Spec S) (e : S) (lo : Nat) :=
  ∃ Δ A Ξ Γ σ L c, Tel P (Δ ++ A :: Ξ) ∧ Blocks P (Δ ++ A :: Ξ) Γ σ ∧
    lo < Γ.length ∧ 2 ≤ Γ.length ∧ R P (Δ ++ A :: Ξ) (seven e) (sort e) ∧
    Survives P Γ Δ σ (seven e) A L c ∧ NoPrefix P Γ Δ σ (residual Δ σ (seven e))

theorem Detail.test (d : Detail P e lo) : Test P e lo := by
  obtain ⟨_, _, _, _, _, z, a, l, j, x, _, _, _, _, ⟨Δ, A, Ξ, rfl, u⟩, _⟩ := d
  obtain ⟨_, _, k, _⟩ := u.present
  exact ⟨Δ, A, Ξ, _, _, _, _, z, a, l, j, x, k, u.permanent⟩

theorem Test.notEP (d : Test P e lo) : ¬ EP P := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, k, _⟩ := d
  exact k.notEP

theorem universalTest (lo : Nat) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Test NormalTelescope.system none lo :=
  ⟨fun h => ((universal lo).mp h).test, fun k h => k.notEP (NormalTelescope.systemEP h)⟩

theorem starTest (lo : Nat) : ¬ EP Delay.P ↔ Test Delay.P () lo :=
  ⟨fun h => ((star lo).mp h).test, Test.notEP⟩

end FrontierResearch.InteriorSupply
