import FrontierResearch.UpperCallFinal
import FrontierResearch.HeadFrame

namespace FrontierResearch.PredicateHead
open Tm Regular
open HeadCall (Recover)
open Spines (feed)
open TwinStream (Head)
open WeakHead (Step)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p q s t : S} {A B : Tm S}
  {u a b f g h m n w z : Tm S} {args : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}

/-- Recovery is at an arbitrary assignment, with no sort required. -/
def SoundBelow (P : Spec S) (Γ : List (Tm S)) (m : Tm S) :=
  ∀ ⦃n⦄, Red m n → Recover P Γ n

theorem det (h : Step m n) (p : Step m z) : n = z := by
  induction h generalizing z with
  | root => cases p with
    | root => rfl
    | left g => cases g
  | left g ih =>
    cases p with
    | root => cases g
    | left j => rw [ih j]

theorem suffix (h : Head m n) (p : Head m (pi A B)) : Head n (pi A B) := by
  induction h with
  | nil => exact p
  | cons s _ i =>
    cases p with
    | nil => cases s
    | cons t q => cases det s t; exact i q

theorem byHead (h : Head f g) (args : List (Tm S)) :
    Head (feed f args) (feed g args) := by
  induction args generalizing f g with
  | nil => exact h
  | cons a _ j => exact j (h.left a)

theorem push (g : Tm S) (args : List (Tm S)) (a : Tm S) :
    app (feed g args) a = feed g (args ++ [a]) := by
  induction args generalizing g with
  | nil => rfl
  | cons b _ i => exact i (app g b)

def Ask (σ : Nat → Tm S) (m : Tm S) :=
  ∃ i args, (∀ j, σ i ≠ var j) ∧ m = feed (var i) args

theorem openStep (h : Step (m.sub σ) n) :
    (∃ z, Step m z ∧ z.sub σ = n) ∨ Ask σ m := by
  induction m generalizing n with
  | var i =>
    refine .inr ⟨i, [], ?_, rfl⟩
    intro j eq
    rw [sub, eq] at h
    cases h
  | app f a ih _ =>
    change Step (app (f.sub σ) (a.sub σ)) n at h
    generalize e : f.sub σ = g at h
    cases h with
    | root =>
      cases f with
      | var i =>
        refine .inr ⟨i, [a], ?_, rfl⟩
        intro j w
        rw [sub, w] at e
        cases e
      | lam => cases e; exact .inl ⟨_, .root, sub_inst _ _ _⟩
      | _ => cases e
    | left t =>
      subst g
      rcases ih t with ⟨_, u, rfl⟩ | ⟨i, args, z, rfl⟩
      · exact .inl ⟨_, .left u, rfl⟩
      exact .inr ⟨_, _, z, push _ args _⟩
  | _ => cases h

end FrontierResearch.PredicateHead
