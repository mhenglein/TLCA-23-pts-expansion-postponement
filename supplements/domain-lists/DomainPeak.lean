import DomainSpine

namespace FrontierResearch.DomainLists
open Tm Regular Uniqueness SortPaths SortRecovery
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m a A B C X Y T U V : Tm S} {p q r s t i j : S} {xs ys : List S}


variable {n : Nat} {J : Tm S → Prop}

/-- Start at a lambda with at least two unmatched binders. Continue
    upwards through bodies and function positions on the same path. -/
inductive Peak : Tm S → Nat → Prop where
  | deep {A m : Tm S} {k : Nat} : Spine (lam A m) (k + 2) → Peak (lam A m) (k + 2)
  | intro {A m : Tm S} {n : Nat} : Peak m n → Peak (lam A m) (n + 1)
  | call {m a : Tm S} {n : Nat} : Peak m (n + 1) → Peak (app m a) n

theorem Peak.spine (h : Peak m n) : Spine m n := by
  induction h with
  | deep d => exact d
  | intro _ ih => exact .intro ih
  | call _ ih => exact .call ih

/-- The order of the paths is relevant. A subtree reached by
    entering an application argument does not count. -/
inductive Within (J : Tm S → Prop) : Tm S → Prop where
  | here {m : Tm S} : J m → Within J m
  | fn {m a : Tm S} : Within J m → Within J (app m a)
  | ann {A m : Tm S} : Within J A → Within J (lam A m)
  | body {A m : Tm S} : Within J m → Within J (lam A m)
  | dom {A B : Tm S} : Within J A → Within J (pi A B)
  | cod {A B : Tm S} : Within J B → Within J (pi A B)

def Balanced (m : Tm S) := Peak m 0

theorem finish (z : Within Balanced m ∨ ∃ n, Peak m n) (d : R P Γ m (sort s)) :
    Within Balanced m := by
  rcases z with h | ⟨_, h⟩
  · exact h
  · cases (h.spine.layers d).eq .endAt
    exact .here h

theorem Site.trace (h : Site P Γ m) (d : R P Γ m T) :
    Within Balanced m ∨ ∃ n, Peak m n := by
  induction h generalizing T with
  | here x =>
    obtain ⟨n, b⟩ := x.deep
    exact .inr ⟨_, .deep b⟩
  | ann _ ih =>
    obtain ⟨_, _, _, _, w⟩ := Repair.generation d
    obtain ⟨_, _, a, _⟩ := Pair.form w
    exact .inl (.ann (finish (ih a) a))
  | body _ ih =>
    obtain ⟨_, _, _, b, _⟩ := Repair.generation d
    rcases ih b with z | ⟨_, k⟩
    · exact .inl (.body z)
    · exact .inr ⟨_, .intro k⟩
  | dom _ ih =>
    obtain ⟨_, rfl⟩ := constantTerm d (.inr ⟨_, _, rfl⟩)
    obtain ⟨_, _, a, _⟩ := Pair.form d
    exact .inl (.dom (finish (ih a) a))
  | cod _ ih =>
    obtain ⟨_, rfl⟩ := constantTerm d (.inr ⟨_, _, rfl⟩)
    obtain ⟨_, _, _, b, _⟩ := Pair.form d
    exact .inl (.cod (finish (ih b) b))
  | fn _ ih =>
    obtain ⟨_, _, f, _⟩ := Pair.appInv d
    rcases ih f with z | ⟨n, k⟩
    · exact .inl (.fn z)
    · cases n with
      | zero => cases k.spine.layers f
      | succ n => exact .inr ⟨_, .call k⟩

theorem peakOfMiss (r : R P Γ m T) (d : D P Γ m (sort q)) (bad : ¬ R P Γ m (sort q)) :
    Within Balanced m := by
  obtain ⟨_, v⟩ := ProductHead.someSort r d
  have h := missing v d (fun g => bad (Repair.exactSort g))
  exact finish (h.trace v) v

theorem flat (ok : ¬ Within Balanced m) (r : R P Γ m T) (d : D P Γ m (sort q)) :
    R P Γ m (sort q) := Classical.byContradiction (fun b => ok (peakOfMiss r d b))

end FrontierResearch.DomainLists
