import FrontierResearch.InteriorSupplyRoute

namespace FrontierResearch.InteriorSupply
open Tm Regular
open NormalTelescope (Rules Tel Supply prod feed tail abs skip)
open VisibleArgument (Position Suffix)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)} {e p s t : S} {A X T E : Tm S}
  {d h m r w x y z : Tm S} {σ : Nat → Tm S} {i l : Nat} {K₀ : Tm S → Tm S}

theorem longer (l : Lookup Δ i T) (Ξ : List (Tm S)) : Lookup (Δ ++ Ξ) i T := by
  induction l with
  | zero => exact .zero
  | succ _ ih => exact .succ ih

theorem younger (d : Supply P (Δ ++ Ξ) Γ σ) : Supply P Δ Γ σ where
  valid := d.valid
  nf i h := d.nf i (by rw [List.length_append]; omega)
  get l := d.get (longer l Ξ)

theorem youngerMap (d : MapTo P .ordinary (Δ ++ Ξ) Γ σ) :
    MapTo P .ordinary Δ Γ σ :=
  ⟨d.valid, fun l => d.vars (longer l Ξ)⟩

theorem earlierMap (d : MapTo P .ordinary (Δ ++ Ξ) Γ σ) :
    MapTo P .ordinary Ξ Γ (skip Δ σ) := by
  induction Δ generalizing σ with
  | nil => exact d
  | cons _ _ ih => exact ih (Regular.tail d)

theorem position (Δ : List (Tm S)) (A E : Tm S) (Ξ : List (Tm S)) (σ : Nat → Tm S)
    (K₀ : Tm S → Tm S) :
    ∃ T, Position (Δ ++ A :: Ξ) σ E K₀ Δ.length T (inner Δ σ E)
       (fun m => K₀ (feed Δ σ m)) ∧ T.sub σ = ann Δ σ A := by
  induction Δ generalizing E σ K₀ with
  | nil =>
    refine ⟨_, .here, ?_⟩
    rw [sub_ren]
    rfl
  | cons X Δ ih =>
    obtain ⟨T, y, h⟩ := ih (lam X E) (tail σ) (fun m => K₀ (app m (σ 0)))
    refine ⟨_, .older y, ?_⟩
    rw [sub_ren]
    exact h

theorem suffix (d : Supply P Δ Γ σ) (s : Suffix K₀) :
    Suffix (fun m => K₀ (feed Δ σ m)) := by
  induction Δ generalizing σ K₀ with
  | nil => exact s
  | cons _ _ ih => exact ih d.older (.more s (d.nf 0 (Nat.zero_lt_succ _)))

theorem abstracted (r : Rules P e) (z : Tel P (Δ ++ Ξ))
    (x : R P (Δ ++ Ξ) m T) (t : R P (Δ ++ Ξ) T (sort e)) :
    R P Ξ (abs Δ m) (prod Δ T) := by
  induction Δ generalizing m T with
  | nil => exact x
  | cons _ _ i =>
    cases z with
    | cons w _ p =>
      have y := Has.prod p t (r.rule _)
      exact i w (.abs x y) y

end FrontierResearch.InteriorSupply
