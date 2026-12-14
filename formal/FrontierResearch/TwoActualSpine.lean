import FrontierResearch.TwoActual

namespace FrontierResearch.TwoActual
open Tm Regular
open NormalTelescope (Supply feed closed skip tail)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p : S} {A T E f g b a d m w : Tm S}
  {σ τ : Nat → Tm S} {ρ : Nat → Nat} {i j k l : Nat}

theorem feedEq (g : ∀ i, i < Z.length → σ i = τ i) (f : Tm S) :
    feed Z σ f = feed Z τ f := by
  induction Z generalizing σ τ with
  | nil => rfl
  | cons _ _ j =>
    rw [feed, feed, g 0 (Nat.zero_lt_succ _), j (σ := tail σ) (τ := tail τ)
      (fun _ l => g _ (Nat.succ_lt_succ l))]

theorem index (v : Valid P .only Z) (l : Lookup Z i A) :
    i < Z.length ∧ ∃ p, R P Z A (sort p) := by
  induction l with
  | zero =>
    obtain ⟨_, a⟩ := ProductHead.previous (v.vars .zero)
    exact ⟨Nat.zero_lt_succ _, _, .wk a a⟩
  | succ _ j =>
    obtain ⟨_, a⟩ := ProductHead.previous (v.vars .zero)
    obtain ⟨k, _, u⟩ := j (valid a)
    exact ⟨Nat.succ_lt_succ k, _, .wk u a⟩

theorem replaceTail (v : Valid P .only Z) (d : Supply P Z Γ σ)
    (g : ∀ i, i < Z.length → σ i = τ i) : Supply P Z Γ τ := by
  refine ⟨d.valid, fun i h => g i h ▸ d.nf i h, ?_⟩
  intro i A l
  obtain ⟨k, _, w⟩ := index v l
  rw [← NormalTelescope.scope w σ τ g, ← g i k]
  exact d.get l

theorem Input.passSub (v : Input P e Z E σ) (m : Tm S) (τ : Nat → Tm S) :
    (pass e Z E m).sub τ = pass e Z E (m.sub τ) := by
  rw [pass, sub, sub, closed v.base, closed v.fn]
  rfl

theorem Input.consume (v : Input P e Z E σ) (a : R P Γ m ((bridge e Z E).ren ρ)) :
    R P Γ (feed Z σ m) (feed Z σ (pass e Z E (var (ρ 0)))) := by
  let τ := fun i => if i < Z.length then σ i else var (ρ (i - Z.length))
  have g : ∀ i, i < Z.length → σ i = τ i := by
    intro i l
    simp [τ, l]
  have d := replaceTail v.tel.valid (ActualIdentity.supplyLonger v.args (valid a)) g
  have w : skip Z τ = fun i => var (S := S) (ρ i) := by
    funext i
    simp [skip, τ, Nat.not_lt.mpr (Nat.le_add_left Z.length i)]
  have b := d.consume (T := feed Z var (pass e Z E (var Z.length))) (f := m)
    (by rw [w, ← ren_as_sub]; exact a)
  rw [NormalTelescope.feedSub, v.passSub, sub,
    show τ Z.length = var (ρ 0) by simp [τ]] at b
  rw [feedEq g m, feedEq g (pass e Z E (var (ρ 0)))]
  exact b

end FrontierResearch.TwoActual
