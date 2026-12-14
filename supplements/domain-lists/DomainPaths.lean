import Recovery

namespace FrontierResearch.DomainLists
open Tm Regular Uniqueness SortPaths SortRecovery
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m a A B C X Y T U V : Tm S} {p q r s t i j : S} {xs ys : List S}

/-- The list runs from the outermost product to the terminal axiom. -/
inductive Forms (P : Spec S) (p : S) : List S → S → Prop where
  | ax {s : S} : P.ax p s → Forms P p [] s
  | more {i s t : S} {xs : List S} :
      P.rule i s t → Forms P p xs s → Forms P p (i :: xs) t

inductive Match (P : Spec S) : List S → List S → Prop where
  | nil : Match P [] []
  | cons {i j : S} {xs ys : List S} :
      Joint P i j → Match P xs ys → Match P (i :: xs) (j :: ys)

theorem Match.length (m : Match P xs ys) : xs.length = ys.length := by
  induction m with
  | nil => rfl
  | cons _ _ e => exact congrArg Nat.succ e

/-- The outermost domain is the actual annotation, so induction
    on that term can also recover the ordinary input there. -/
def Fits (P : Spec S) (i j q : S) (xs : List S) :=
  ∃ s, Forms P q (i :: xs) s ∨ Forms P q (j :: xs) s

def CompatibleLists (P : Spec S) :=
  ∀ ⦃p q i j xs ys s t⦄, Joint P p q → Joint P i j → Match P xs ys →
    Forms P p (i :: xs) s → Forms P q (j :: ys) t → Fits P i j q xs

theorem Forms.change (h : Forms P p xs s) (g : AxStable P) (a : Joint P p q) :
    Forms P q xs s := by
  induction h with
  | ax r => exact .ax (g a r)
  | more f _ k => exact .more f k

theorem ofStable (h : AxStable P) : CompatibleLists P :=
  fun _ _ _ _ _ _ _ _ g _ _ a _ => ⟨_, .inl (a.change h g)⟩

/-- A potential failure uses an internal domain in addition to the
    actual annotation, and genuinely different terminal sorts. -/
structure Mismatch (P : Spec S) (p q i j : S) (xs ys : List S) (s t : S) : Prop where
  terminal : Joint P p q
  outer : Joint P i j
  inner : Match P xs ys
  first : Forms P p (i :: xs) s
  second : Forms P q (j :: ys) t
  blocked : ¬ Fits P i j q xs

theorem Mismatch.ne (h : Mismatch P p q i j xs ys s t) : p ≠ q ∧ xs ≠ ys := by
  constructor
  · rintro rfl
    exact h.blocked ⟨_, .inl h.first⟩
  · rintro rfl
    exact h.blocked ⟨_, .inr h.second⟩

theorem Mismatch.long (h : Mismatch P p q i j xs ys s t) :
    2 ≤ (i :: xs).length ∧ (i :: xs).length = (j :: ys).length := by
  have e := h.inner.length
  have n := h.ne.2
  cases xs <;> cases ys <;> simp_all

end FrontierResearch.DomainLists
