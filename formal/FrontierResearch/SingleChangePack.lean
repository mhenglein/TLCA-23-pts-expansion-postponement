import FrontierResearch.SingleChangeCriterion

namespace FrontierResearch.SingleChange
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p t : S}
  {g m T U A : Tm S}
  {τ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {V d : Tm S}
open NormalTelescope (Tel Rules)
open NormalTelescope (prod dummy)
variable {h : Nat}
open NormalTelescope (dummySort closedRen)

theorem includeVars (l : Lookup Γ i T) (Δ : List (Tm S)) : Lookup (Γ ++ Δ) i T := by
  induction l with
  | zero => exact .zero
  | succ _ j => exact .succ j

theorem longer (d : Valid P .only (Γ ++ Δ)) (x : R P Γ m T) :
    R P (Γ ++ Δ) m T := by
  have u : MapTo P .only Γ (Γ ++ Δ) var :=
    ⟨d, fun h => by rw [sub_id]; exact d.vars (includeVars h _)⟩
  have v := transport x u
  rwa [sub_id, sub_id] at v

theorem concat (v : Valid P .only Γ) (w : Valid P .only Δ) : Valid P .only (Γ ++ Δ) := by
  induction Γ with
  | nil => exact w
  | cons _ _ i =>
    obtain ⟨_, g⟩ := ProductHead.previous (v.vars .zero)
    have h := i (valid g)
    exact h.extend (longer h g)

theorem pack (r : Rules P e) (v : Valid P .only Γ)
    (x : R P (Γ ++ Δ) T (sort e)) : R P Δ (prod Γ T) (sort e) := by
  induction Γ generalizing T with
  | nil => exact x
  | cons A Γ i =>
    obtain ⟨_, y⟩ := ProductHead.previous (v.vars .zero)
    obtain ⟨_, u⟩ := ProductHead.previous ((valid x).vars .zero)
    exact i (valid y) (.prod u x (r.rule _))

theorem packClosed (r : Rules P e) (x : R P Γ T (sort e)) :
    R P [] (prod Γ T) (sort e) :=
  pack r (valid x) (by simpa using x)

theorem unpack (v : Valid P .only Γ) (w : Valid P .only Δ)
    (d : SomeSort P Δ (prod Γ T)) : SomeSort P (Γ ++ Δ) T := by
  induction Γ generalizing T with
  | nil => exact d
  | cons A Γ i =>
    obtain ⟨_, y⟩ := ProductHead.previous (v.vars .zero)
    obtain ⟨_, _, k, p⟩ := i (valid y) (T := pi A T) d
    obtain ⟨_, _, rfl, l, h⟩ := k.pi_inv
    obtain ⟨_, q⟩ := codomain p
    exact ⟨_, _, h, returnUp (longer (concat (valid y) w) y) l q⟩

theorem unpackClosed (v : Valid P .only Γ) (d : SomeSort P [] (prod Γ T)) :
    SomeSort P Γ T := by
  simpa using unpack v Tel.nil.valid d

theorem packRed (Γ : List (Tm S)) (k : Red T U) : Red (prod Γ T) (prod Γ U) := by
  induction Γ generalizing T U with
  | nil => exact k
  | cons _ _ i => exact i (.pi .refl k)

theorem stripDummy (v : Valid P .only Γ) (d : SomeSort P Γ (dummy e U)) :
    SomeSort P Γ U := by
  obtain ⟨_, _, g, y⟩ := d
  obtain ⟨_, _, rfl, _, k⟩ := g.pi_inv
  obtain ⟨_, p⟩ := codomain y
  obtain ⟨_, w, u⟩ := NormalTelescope.strip v k p
  exact ⟨_, _, w, u⟩

/-- Remove an arbitrary older block. The precursor supplies only
    closedness of the newly packed term. -/
theorem dropOlder (r : Rules P e) (w : R P Γ T (sort e)) (h : Red T U)
    (d : SomeSort P (Γ ++ Δ) U) : SomeSort P Γ U := by
  obtain ⟨V, _, g, x⟩ := d
  have j := pack r (valid w) (dummySort r x)
  have p := packClosed r (dummySort r w)
  have cv : Red (prod Γ (dummy e T)) (prod Γ (dummy e V)) :=
    packRed Γ (.pi .refl ((h.trans g).ren _))
  have stable (ρ : Nat → Nat) :
      (prod Γ (dummy e V)).ren ρ = prod Γ (dummy e V) :=
    (Thin.through (ρ := ρ) (τ := id) cv (by rw [closedRen p, Spines.renId])).trans
      (Spines.renId _)
  have y : R P [] (prod Γ (dummy e V)) (sort e) := by
    clear x
    induction Δ with
    | nil => exact j
    | cons _ _ i =>
      obtain ⟨_, u⟩ := ProductHead.previous ((valid j).vars .zero)
      have k := Thin.drop (valid u) j (m := prod Γ (dummy e V))
        (by rw [stable]; exact .refl)
      rw [stable] at k
      exact i (by exact k)
  have t := stripDummy (valid w) (unpackClosed (valid w) (T := dummy e V) ⟨_, _, .refl, y⟩)
  obtain ⟨_, _, l, z⟩ := t
  exact ⟨_, _, g.trans l, z⟩

end FrontierResearch.SingleChange
