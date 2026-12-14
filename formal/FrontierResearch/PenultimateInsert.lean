import FrontierResearch.Penultimate

namespace FrontierResearch.Penultimate
open Tm Regular
open NormalTelescope (Tel Supply closed closedRen Blocks)
open ExtraArgument.Fixed (NF)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p s t : S} {A T : Tm S}
  {u v a b c d g h x y z : Tm S} {σ τ : Nat → Tm S} {i j k l : Nat}

def Added (Z : List (Tm S)) (σ τ : Nat → Tm S) (a : Tm S) :=
  (∀ i, i < Z.length → τ i = σ i) ∧ τ Z.length = a

theorem split (x : R P [] A (sort s)) (g : Lookup (Z ++ [A]) i T) :
    Lookup Z i T ∨ i = Z.length ∧ T = A := by
  induction Z generalizing i T with
  | nil =>
    cases g with
    | zero => exact .inr ⟨rfl, closedRen x _⟩
    | succ k => cases k
  | cons _ _ ih =>
    cases g with
    | zero => exact .inl .zero
    | succ k =>
      rcases ih k with l | ⟨rfl, rfl⟩
      · exact .inl (.succ l)
      · exact .inr ⟨rfl, closedRen x _⟩

theorem within (g : Lookup Z i T) : i < Z.length := by
  induction g with
  | zero => exact Nat.zero_lt_succ _
  | succ _ j => exact Nat.succ_lt_succ j

theorem base (z : Tel P Z) (d : Supply P Z [] σ)
    (x : R P [] A (sort s)) (v : NF a) (p : R P [] a A) (k : Added Z σ τ a) :
    Supply P (Z ++ [A]) [] τ where
  valid := d.valid
  nf i h := by
    by_cases l : i < Z.length
    · rw [k.1 i l]; exact d.nf i l
    · simp at h
      have e : i = Z.length := by omega
      rw [e, k.2]
      exact v
  get g := by
    rcases split x g with l | ⟨eq, e⟩
    · obtain ⟨_, b⟩ := FailedReturn.assigned z.valid l
      rw [k.1 _ (within l), NormalTelescope.scope b τ σ k.1]
      exact d.get l
    · rw [eq, e, k.2, closed x]
      exact ⟨_, p, .red .refl⟩

theorem added (z : Tel P Z) (d : Blocks P Z Γ σ)
    (x : R P [] A (sort s)) (v : NF a) (p : R P [] a A) :
    ∃ τ, Blocks P (Z ++ [A]) Γ τ ∧ Added Z σ τ a := by
  induction d with
  | @base Z σ d =>
    let τ := fun i => if i < Z.length then σ i else a
    have k : Added Z σ τ a := ⟨fun _ h => if_pos h, if_neg (Nat.lt_irrefl _)⟩
    exact ⟨_, .base (base z d x v p k), k⟩
  | more _ y c ih =>
    cases z with
    | cons u _ t =>
      obtain ⟨τ, h, k⟩ := ih u
      refine ⟨lift τ, .more h y ?_, ?_, ?_⟩
      · rwa [NormalTelescope.scope t _ _ k.1]
      · rintro (_ | i) l
        · rfl
        · rw [lift, lift, k.1 i (Nat.lt_of_succ_lt_succ l)]
      · rw [List.length_cons, lift, k.2, closedRen p]

end FrontierResearch.Penultimate
