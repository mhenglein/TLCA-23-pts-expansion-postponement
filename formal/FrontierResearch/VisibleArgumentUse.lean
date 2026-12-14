import FrontierResearch.VisibleArgumentTransfer

namespace FrontierResearch.VisibleArgument
open Tm Regular
open ContextStep (sh)
open DependentDomain (Firm)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {p s t : S}
  {T U Y A f g B X V W a b : Tm S} {i j k l : Nat} {d : Tm S} {F : Nat → Tm S → Tm S → Prop}

/-- A set of available products. No bound is imposed on how many
    independent products may be passed before a visible argument. -/
def Products (P : Spec S) (Γ : List (Tm S)) (i : Nat) (A B : Tm S) :=
  ∃ F, Good P Γ F ∧ F i A B

theorem allGood (P : Spec S) (Γ : List (Tm S)) : Good P Γ (Products P Γ) := by
  rintro _ _ _ ⟨F, w, g⟩
  cases w g with
  | last v => exact .last v
  | more k y a => exact .more k y ⟨F, w, a⟩

theorem Family.allowed (v : Family P Γ i A B) : Products P Γ i A B := by
  refine ⟨Family P Γ, ?_, v⟩
  exact fun u => .last u

theorem next (g : Products P Γ i X Y) (f : Firm P (pi A (sh (pi X Y))))
    (x : R P Γ (pi A (sh (pi X Y))) (sort p)) :
    Products P Γ i A (sh (pi X Y)) := by
  let W := fun j U V => Products P Γ j U V ∨ (j = i ∧ U = A ∧ V = sh (pi X Y))
  refine ⟨W, ?_, .inr ⟨rfl, rfl, rfl⟩⟩
  rintro _ _ _ (h|⟨rfl,rfl,rfl⟩)
  · cases allGood P Γ h with
    | last v => exact .last v
    | more k y a => exact .more k y (.inl a)
  · exact .more f x (.inl g)

def Fits (P : Spec S) (Γ : List (Tm S)) (a T : Tm S) :=
  Output P (Products P Γ) Γ a T

theorem Fits.project (h : Fits P Γ a T) (r : Red T V) : Fits P Γ a V := by
  obtain ⟨_, p, x⟩ := h
  obtain ⟨_, q, k⟩ := p.project r
  exact ⟨_, q, .reduce rfl x k⟩

theorem fit (h : Products P Γ i X Y) (x : R P Γ a (pi X Y)) (v : Conv A (pi X Y)) :
    Fits P Γ a A := ⟨_, .family h v, x⟩

theorem replace (u : Fits P Γ a A) (d : R P (A :: Γ) b B) :
    ∃ U, Red (B.inst a) U ∧ R P Γ (b.inst a) U := by
  obtain ⟨_, h, t⟩ := u
  apply Output.finish (F := Products P Γ)
  apply transfer d
  refine ⟨valid t, allGood _ _, ?_⟩
  intro i T l
  rw [← inst]
  cases l with
  | zero => rw [inst_ren_succ]; exact ⟨_, h, t⟩
  | succ g => rw [inst_ren_succ]; exact ⟨_, .same, (valid t).vars g⟩

theorem move (h : Products P Γ i X Y) (v : Conv A (pi X Y)) (w : Red U (pi X Y))
    (x : R P Γ U (sort s)) (d : R P (A :: Γ) b B) :
    ∃ V, Red B V ∧ R P (U :: Γ) b V := by
  have a : Images P (Up (Products P Γ)) (A :: Γ) (U :: Γ) var := by
    refine ⟨(valid x).extend x, Good.up (allGood _ _) x, ?_⟩
    intro j T p
    rw [sub_id]
    cases p with
    | zero =>
      have l : Trace P (Products P Γ) Γ A (pi X Y) := .family h v
      exact ⟨_, l.up x, .reduce rfl (.start x) (w.ren _)⟩
    | succ g => exact ⟨_, .same, .wk ((valid x).vars g) x⟩
  have k := (transfer d a).finish
  rwa [sub_id, sub_id] at k

end FrontierResearch.VisibleArgument
