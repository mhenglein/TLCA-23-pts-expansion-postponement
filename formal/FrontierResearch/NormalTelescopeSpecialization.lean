import FrontierResearch.NormalTelescopeCall

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}
open NormalReturn (arr arrRen)

open HeadCall (CanType)

def ClosedSpecializes (P : Spec S) (e : S) :=
  ∀ {Z E σ}, Tel P Z → R P Z E (sort e) → NF E → Supply P Z [] σ →
    ∃ U s, Red (E.sub σ) U ∧ R P [] U (sort s)

theorem strip (v : Valid P .only Γ) (r : Red (sh m) n) (d : R P (A :: Γ) n (sort s)) :
    ∃ U, Red m U ∧ R P Γ U (sort s) := by
  have w := r.ren Nat.pred
  rw [Thin.lower] at w
  exact ⟨_, w, Thin.drop v d r⟩

/-- Inverting the body assignment forces a *reduct* of E(q).
    The input product is normal even if E(q) has no normal form. -/
theorem specializes (r : Rules P e) (test : Family P e) : ClosedSpecializes P e := by
  intro Z E σ z w ne d
  have p := closeProd r z w
  have a := anywhere p d.valid
  have j := Has.start a
  rw [closedRen p] at j
  have d' := d.up a
  have x := d'.use p j
  obtain ⟨_, u⟩ := wrapTyped test z w ne d' x (d'.neutral 0).1 (.red .refl)
    (.inl ⟨σ, rfl, d, rfl, rfl⟩)
  obtain ⟨_, _, _, y, g⟩ := Repair.generation u
  obtain ⟨_, b⟩ := codomain g
  have q : Lookup (sort e :: prod Z E :: []) 1 (prod Z E) := by
    have eq : sh (sh (prod Z E)) = prod Z E := by
      unfold sh
      rw [closedRen p, closedRen p]
    have l : Lookup (sort e :: prod Z E :: []) 1 (sh (sh (prod Z E))) := .succ .zero
    rwa [eq] at l
  unfold sh at y
  rw [feedRen] at y
  have t := principalClosed p q y
  change Red (E.sub (fun i => sh (sh (σ i)))) _ at t
  have eq : E.sub (fun i => sh (sh (σ i))) = sh (sh (E.sub σ)) := by
    unfold sh
    rw [ren_sub, ren_sub]
  rw [eq] at t
  obtain ⟨_, u', srt⟩ := strip d'.valid t b
  obtain ⟨_, v', out⟩ := strip d.valid u' srt
  exact ⟨_, _, v', out⟩

end FrontierResearch.NormalTelescope
