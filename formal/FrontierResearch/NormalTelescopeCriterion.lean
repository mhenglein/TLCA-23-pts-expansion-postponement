import FrontierResearch.NormalTelescopeFactor

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}
open NormalReturn (arr arrRen)
variable {w v u : Params P} {ψ : Nat → Nat}
variable {M N F G : Tm S} {o : S}

open Guard

/-- One fresh sort, distinct from the distinguished sort in Ω. -/
def system := extendBy Universal.Ω (fun _ => True) (fun _ => True)

theorem rules : Rules system none :=
  ⟨⟨trivial, by rintro (_ | _) <;> trivial⟩, by rintro (_ | _) <;> trivial⟩

theorem starRules : Rules Delay.P () :=
  ⟨⟨trivial, fun _ => trivial⟩, fun _ => trivial⟩

/-- The recovered subject is necessarily old, even though no restriction
    was imposed on the assignment recovered for it. -/
theorem pullBack (h : HeadCall.Test system) : HeadCall.Test Universal.Ω := by
  intro Γ A b a T d
  have x : R system (Γ.map up) (app (lam (up A) (up b)) (up a)) (up T) :=
    FiniteTable.translate some (fun g => g) (fun g => g) d
  obtain ⟨v, r, U, k⟩ := h x
  have i : Red (up (b.inst a)) v := by
    unfold up
    rw [instanceEq]
    exact r
  have old : Old (Γ.map up) := by
    intro y hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact cleanUp _
  let p : Universal.Code := none
  have g := (reflectExtension p k old (cleanRed i (cleanUp _))).2
  have eq : back p ∘ up = id := funext (backUp p)
  rw [List.map_map, eq, List.map_id] at g
  have s : Red (back p (up (b.inst a))) (back p v) := reduces _ i
  rw [backUp] at s
  exact ⟨_, s, _, g⟩

theorem universal (lo : Nat) :
    (∀ (I : Type u) (H : Spec I), EP H) ↔ Good system lo := by
  refine ⟨fun h => ofEP ?_ lo, fun h => HeadCall.universal.mpr
    (pullBack (calls rules (family rules (toTest rules lo h))))⟩
  exact HeadCall.universal.{0}.mpr (HeadCall.universal.{u}.mp h) _ system

theorem single (lo : Nat) : EP Delay.P ↔ Good Delay.P lo :=
  ⟨fun h => ofEP h lo, fun h => HeadCall.single.mpr (calls starRules (family starRules (toTest starRules lo h)))⟩

theorem universalTest : (∀ (I : Type u) (H : Spec I), EP H) ↔ Test system none :=
  ⟨fun h => toTest rules 0 ((universal 0).mp h),
    fun h => HeadCall.universal.mpr (pullBack (calls rules (family rules h)))⟩

theorem singleTest : EP Delay.P ↔ Test Delay.P () :=
  ⟨fun h => toTest starRules 0 (ofEP h 0), fun h => HeadCall.single.mpr (calls starRules (family starRules h))⟩

theorem universalFamily : (∀ (I : Type u) (H : Spec I), EP H) ↔ Family system none :=
  ⟨fun h => family rules (universalTest.mp h),
    fun h => HeadCall.universal.mpr (pullBack (calls rules h))⟩

theorem singleFamily : EP Delay.P ↔ Family Delay.P () :=
  ⟨fun h => family starRules (singleTest.mp h),
    fun h => HeadCall.single.mpr (calls starRules h)⟩

end FrontierResearch.NormalTelescope
