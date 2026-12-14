import FrontierResearch.DependentTransportSupply

namespace FrontierResearch.DependentTransport
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open SupplyReturn (layer layerDev layerPlug layerMono Reaches Allowed)

open SupplyReturn (Right Mixed layerRed adjustedSort mixedTyped)

/-- Change a declaration to a sorted normal right chain. The term under
    the binder may refer to the variable in dependent positions. -/
theorem changeDomain (u : R P Γ X (sort s)) (r : Right X) (c : Conv A X)
    (y : R P (A :: Γ) B (sort t)) (n : NF B) : R P (X :: Γ) B (sort t) := by
  let F := fun Y => Y = sh X
  have h : Mixed P (A :: Γ) (X :: Γ) F var := by
    refine ⟨(valid u).extend u, fun _ => .var, ?_, ?_⟩
    · rintro Y (eq : Y = sh X)
      cases eq
      exact ⟨r.ren _, _, .wk u u⟩
    intro i U l
    have v := layerRed var U
    rw [sub_id] at v
    cases l with
    | zero =>
      exact ⟨_, .inr ⟨_, rfl, .atEnd .self ((Conv.red v).symm.trans (Spines.convRen c _))⟩,
        .start u⟩
    | succ g => exact ⟨_, .inl rfl, .reduce rfl (.wk ((valid u).vars g) u) v⟩
  have j := adjustedSort (F := F) (s := t) (mixedTyped y h)
  rwa [layerDev h.nf n, sub_id, n.frozen (Par.id _).triangle.red] at j

/-- Conditions on a domain only. A literal normal domain can be dependent. -/
def Flexible (P : Spec S) (Γ : List (Tm S)) (A : Tm S) :=
  NF A ∨ ∃ X s, Conv A X ∧ Right X ∧ R P Γ X (sort s)

theorem rebuild (x : R P Γ (pi A B) (sort s)) (a : Flexible P Γ A)
    (d : Reaches P (A :: Γ) B) : Reaches P Γ (pi A B) := by
  obtain ⟨_, _, h, y, g⟩ := Pair.form x
  obtain ⟨_, _, l, n, t⟩ := d
  have w := n.retype t (Subject.reduction (Subject.sound y) l)
  rcases a with v | ⟨X, _, c, r, z⟩
  · exact ⟨_, _, .pi .refl l, .pi v n, .prod h w g⟩
  have u := r.nf.down c
  have k := r.nf.retype z (Subject.reduction (Subject.sound h) u)
  exact ⟨_, _, .pi u l, .pi r.nf n, .prod k (changeDomain z r c w n) g⟩

theorem below (h : Reaches P Γ T) (c : Conv T U) : Reaches P Γ U := by
  obtain ⟨_, _, r, v, x⟩ := h
  exact ⟨_, _, v.down (c.symm.trans (.red r)), v, x⟩

theorem weaken (h : Reaches P Γ T) (x : R P Γ A (sort s)) :
    Reaches P (A :: Γ) (sh T) := by
  obtain ⟨_, _, r, v, y⟩ := h
  exact ⟨_, _, r.ren Nat.succ, v.ren _, .wk y x⟩


end FrontierResearch.DependentTransport
