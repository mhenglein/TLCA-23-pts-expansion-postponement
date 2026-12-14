import FrontierResearch.SupplyReturnAfter

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalReturn (up)
open NormalTelescope (tail)

variable {F : Tm S → Prop}

/-- All replacement assignments live outside subsequent binders. -/
def Raised (F : Tm S → Prop) (Y : Tm S) := ∃ X, F X ∧ Y = sh X

def Targets (P : Spec S) (Γ : List (Tm S)) (F : Tm S → Prop) :=
  ∀ {X}, F X → Right X ∧ ∃ s, R P Γ X (sort s)

def Adjust (F : Tm S → Prop) (T U : Tm S) := T = U ∨ ∃ X, F X ∧ Link X T U

theorem Adjust.conv (h : Adjust F T U) : Conv T U := by
  rcases h with rfl | ⟨_, _, c⟩
  · exact .red .refl
  · exact c.conv

theorem Adjust.up (h : Adjust F T U) : Adjust (Raised F) (sh T) (sh U) := by
  rcases h with rfl | ⟨_, a, c⟩
  · exact .inl rfl
  · exact .inr ⟨_, ⟨_, a, rfl⟩, c.up⟩

theorem Adjust.cod (h : Adjust (Raised F) T U) (A : Tm S) : Adjust F (pi A T) (pi A U) := by
  rcases h with rfl | ⟨_, ⟨_, a, rfl⟩, c⟩
  · exact .inl rfl
  · exact .inr ⟨_, a, .cod c⟩

theorem Adjust.project (h : Adjust F T U) (r : Red T Y) :
    ∃ V, Adjust F Y V ∧ Red U V := by
  rcases h with rfl | ⟨_, a, c⟩
  · exact ⟨_, .inl rfl, r⟩
  · obtain ⟨_, q, v⟩ := c.project r
    exact ⟨_, .inr ⟨_, a, q⟩, v⟩

theorem Adjust.sorted (h : Adjust F T U) (u : Targets P Γ F) (y : R P Γ T (sort s)) :
    R P Γ U (sort s) := by
  rcases h with rfl | ⟨_, a, c⟩
  · exact y
  · obtain ⟨g, _, x⟩ := u a
    exact c.rightSort g x y

theorem Adjust.apply (h : Adjust F (pi A B) U) (u : Targets P Γ F) (x : R P Γ f U)
    (g : R P Γ a Y) (c : Conv Y A) :
    ∃ V, Adjust F (B.inst a) V ∧ R P Γ (app f a) V := by
  rcases h with rfl | ⟨_, t, l⟩
  · exact ⟨_, .inl rfl, NormalTelescope.applyConv x g c⟩
  · obtain ⟨_, v, y⟩ := l.rightApp (u t).1 x g c
    exact ⟨_, .inr ⟨_, t, v⟩, y⟩

structure Mixed (P : Spec S) (Z Γ : List (Tm S)) (F : Tm S → Prop) (σ : Nat → Tm S) : Prop where
  valid : Valid P .only Γ
  nf : ∀ j, NF (σ j)
  targets : Targets P Γ F
  vars : ∀ {i T}, Lookup Z i T → ∃ U, Adjust F (layer σ T) U ∧ R P Γ (σ i) U

theorem Mixed.extend (h : Mixed P Z Γ F σ) (x : R P Γ (layer σ A) (sort s)) :
    Mixed P (A :: Z) (layer σ A :: Γ) (Raised F) (lift σ) where
  valid := h.valid.extend x
  nf := liftNF h.nf
  targets := by
    rintro _ ⟨_, g, rfl⟩
    obtain ⟨p, _, d⟩ := h.targets g
    exact ⟨p.ren _, _, .wk d x⟩
  vars l := by
    cases l with
    | zero => rw [← layerShift]; exact ⟨_, .inl rfl, .start x⟩
    | succ l =>
      obtain ⟨_, a, u⟩ := h.vars l
      rw [← layerShift]; exact ⟨_, a.up, .wk u x⟩

theorem Mixed.tail (h : Mixed P (A :: Z) Γ F σ) : Mixed P Z Γ F (tail σ) where
  valid := h.valid
  nf j := h.nf (j+1)
  targets := h.targets
  vars l := by
    have x := h.vars (.succ l)
    rwa [layerTail] at x

end FrontierResearch.SupplyReturn
