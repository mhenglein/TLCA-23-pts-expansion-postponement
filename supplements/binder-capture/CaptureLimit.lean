import CaptureCompare
import HeadFinal

/-! Any typed presentation from the previous supplement has a raw
presentation. Use only the actual indices of a well-scoped template. -/
namespace FrontierResearch.BinderCapture
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

open ContextStep (sh)
open TwinStream (Head)
open NeutralReflect (Generated)

open HeadDelivery (Closure Program Surface Excluded BadLeaf)
open NeutralReflect (Tree)
variable {e : S}

theorem findType (h : i < Γ.length) : ∃ T, Lookup Γ i T := by
  induction Γ generalizing i with
  | nil => cases h
  | cons X Γ ih =>
    cases i with
    | zero => exact ⟨_, .zero⟩
    | succ i =>
      obtain ⟨_, k⟩ := ih (Nat.lt_of_succ_lt_succ h)
      exact ⟨_, .succ k⟩

theorem bounded (h : R P Γ m T) (n : NF m) (v : ∀ i, i < Γ.length → Made (σ i)) :
    Made (m.sub σ) := by
  let τ := fun i => if i < Γ.length then σ i else var i
  rw [NormalTelescope.scope h σ τ (fun _ k => (if_pos k).symm)]
  apply Made.put n
  intro i
  by_cases w : i < Γ.length
  · rw [show τ i = σ i from if_pos w]
    exact v i w
  · rw [show τ i = var i from if_neg w]
    exact .var _

theorem closure (h : Closure P Γ m T) : Made m := by
  induction h with
  | nf n => exact .normal n
  | app _ _ l k => exact .app l k
  | conv _ _ _ i => exact i
  | subst _ _ d n _ _ _ ih =>
    apply bounded d n
    intro i l
    obtain ⟨_, k⟩ := findType l
    exact ih k

theorem program (h : Program P e Γ m T) : Made m := by
  obtain ⟨_, _, _, _, _, v, _, _, d, n, _, q⟩ := h
  have x := bounded d n (fun i k => Made.normal (v.nf i k))
  exact (((x.app (.var 0)).app (.var 1)).head (q _ _)).parts.2

theorem tree (h : Tree m) : Made m := by
  induction h with
  | nf n => exact .normal n
  | app _ _ l k => exact .app l k

theorem Outside.surface (z : Outside m) : ¬ Surface m :=
  fun ⟨_, h, n⟩ => z ⟨_, h, tree n⟩

theorem Outside.excluded (z : Outside m) (P : Spec S) (e : S) (T : Tm S) :
    Excluded P e m T := by
  intro v j
  exact ⟨fun p => z ⟨_, j, program p⟩, fun p => z ⟨_, j, closure p⟩,
    (z.later j).surface, HeadDelivery.persistent z.surface j⟩

theorem Outside.all (z : Outside m) (P : Spec S) (Γ : List (Tm S)) (e : S) :
    ∀ ⦃v⦄, Red m v → (¬ Generated P Γ v) ∧ (¬ PrincipalSupply.WN v) ∧
      (¬ Surface v) ∧ BadLeaf v ∧ ∀ T, (¬ Program P e Γ v T) ∧ (¬ Closure P Γ v T) := by
  intro v j
  exact ⟨(z.later j).notGenerated, (z.later j).noForm, (z.later j).surface,
    HeadDelivery.persistent z.surface j,
    fun _ => ⟨fun p => z ⟨_, j, program p⟩, fun p => z ⟨_, j, closure p⟩⟩⟩

end FrontierResearch.BinderCapture
