import FrontierResearch.PredicateHead

namespace FrontierResearch.PredicateHead
open Tm Regular
open Spines (feed)
open TwinStream (Head)
universe u
variable {S : Type u} {e q s t : S} {A B X Y : Tm S} {v a b d g h m n w y z : Tm S}
  {args : List (Tm S)} {σ : Nat → Tm S} {i j k l : Nat}

def Demands (σ : Nat → Tm S) (m : Tm S) :=
  ∃ i args, (∀ j, σ i ≠ var j) ∧ Head m (feed (var i) args)

theorem openHead (h : Head (m.sub σ) n) :
    (∃ z, Head m z ∧ z.sub σ = n) ∨ Demands σ m := by
  generalize eq : m.sub σ = w at h
  induction h generalizing m with
  | nil => exact .inl ⟨_, .nil, eq⟩
  | cons s _ i =>
    subst_vars
    rcases openStep s with ⟨_, k, e⟩ | ⟨_, _, q, rfl⟩
    · rcases i e with ⟨_, l, rfl⟩ | ⟨_, _, y, l⟩
      · exact .inl ⟨_, .cons k l, rfl⟩
      exact .inr ⟨_, _, y, .cons k l⟩
    exact .inr ⟨_, _, q, .nil⟩

theorem splitPi (h : Head (m.sub σ) (pi A B)) :
    (∃ X Y, Head m (pi X Y)) ∨ Demands σ m := by
  rcases openHead h with ⟨t, k, g⟩ | d
  · cases t with
    | pi => exact .inl ⟨_, _, k⟩
    | var =>
      refine .inr ⟨_, [], ?_, k⟩
      intro j y
      rw [sub, y] at g
      cases g
    | _ => cases g
  exact .inr d

theorem splitLam (h : Head (m.sub σ) (lam A b)) :
    (∃ X y, Head m (lam X y)) ∨ Demands σ m := by
  rcases openHead h with ⟨t, k, g⟩ | d
  · cases t with
    | lam => exact .inl ⟨_, _, k⟩
    | var =>
      refine .inr ⟨_, [], ?_, k⟩
      intro j y
      rw [sub, y] at g
      cases g
    | _ => cases g
  exact .inr d

theorem unique (h : Demands (single a) m) : ∃ args, Head m (feed (var 0) args) := by
  obtain ⟨i, _, v, k⟩ := h
  cases i with
  | zero => exact ⟨_, k⟩
  | succ i => exact (v i rfl).elim

end FrontierResearch.PredicateHead
