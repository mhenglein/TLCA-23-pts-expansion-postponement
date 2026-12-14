import DomainReplay

namespace FrontierResearch.DomainLists
open Tm Regular Uniqueness SortPaths SortRecovery
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m a A B C X Y T U V : Tm S} {p q r s t i j : S} {xs ys : List S}

/-- At the selected lambda the body already has the new assignment
    in R. No formation of the resulting product is possible in R. -/
def Critical (P : Spec S) (Γ : List (Tm S)) (A m : Tm S) :=
  ∃ B C U p q i j xs ys s t,
    R P (A :: Γ) m B ∧ R P Γ (pi A B) (sort s) ∧
    D P (A :: Γ) m C ∧ D P Γ (pi A C) (sort t) ∧
    Tail p q B U ∧ Conv U C ∧ R P (A :: Γ) m U ∧
    (∀ r, ¬ R P Γ (pi A U) (sort r)) ∧
    R P Γ A (sort i) ∧ R P Γ A (sort j) ∧ Record P q (A :: Γ) U xs ∧
    Mismatch P p q i j xs ys s t

/-- Exactly the written subterms followed by the comparison.
    There is no descent into an application argument or a reduct. -/
inductive Site (P : Spec S) : List (Tm S) → Tm S → Prop where
  | here {Δ : List (Tm S)} {A b : Tm S} : Critical P Δ A b → Site P Δ (lam A b)
  | ann {Δ : List (Tm S)} {A b : Tm S} : Site P Δ A → Site P Δ (lam A b)
  | body {Δ : List (Tm S)} {A b : Tm S} : Site P (A :: Δ) b → Site P Δ (lam A b)
  | dom {Δ : List (Tm S)} {A B : Tm S} : Site P Δ A → Site P Δ (pi A B)
  | cod {Δ : List (Tm S)} {A B : Tm S} : Site P (A :: Δ) B → Site P Δ (pi A B)
  | fn {Δ : List (Tm S)} {f a : Tm S} : Site P Δ f → Site P Δ (app f a)

theorem critical (d : R P (A :: Γ) m B) (w : R P Γ (pi A B) (sort s))
    (u : D P (A :: Γ) m C) (v : D P Γ (pi A C) (sort t))
    (sameA : ∀ ⦃i j⦄, R P Γ A (sort i) → D P Γ A (sort j) → R P Γ A (sort j))
    (alt : Compare P (A :: Γ) m B C)
    (no : ¬ Compare P Γ (lam A m) (pi A B) (pi A C)) : Critical P Γ A m := by
  rcases alt with e | ⟨p, q, U, jt, z, e, new⟩
  · exact (no (.inl (piCod _ e))).elim
  have missed : ∀ r, ¬ R P Γ (pi A U) (sort r) := by
    intro r formed
    exact no (.inr ⟨_, _, _, jt, .next z, piCod _ e, .abs new formed⟩)
  obtain ⟨i, _, x, y, f⟩ := Pair.form w
  cases view v with
  | prod a b k g =>
    cases sortEq g
    have x' := sameA x a
    obtain ⟨xs, ys, l, h, mat, recd⟩ := read z y b e
    refine ⟨_, _, _, p, q, i, _, xs, ys, s, t, d, w, u, v, z, e, new, missed, x, x', recd,
      jt, joint (Subject.sound x) a (.red .refl), mat, .more f l, .more k h, ?_⟩
    rintro ⟨r, g | g⟩
    · exact missed r ((Record.more x recd).build g)
    · exact missed r ((Record.more x' recd).build g)

theorem Site.mismatch (h : Site P Γ m) :
    ∃ p q i j xs ys s t, Mismatch P p q i j xs ys s t := by
  induction h with
  | here z =>
    obtain ⟨_, _, _, p, q, i, j, xs, ys, s, t, _, _, _, _, _, _, _, _, _, _, _, k⟩ := z
    exact ⟨_, _, _, _, _, _, _, _, k⟩
  | ann _ ih | body _ ih | dom _ ih | cod _ ih | fn _ ih => exact ih

theorem Site.incompatible (h : Site P Γ m) (ok : CompatibleLists P) : False := by
  obtain ⟨_, _, _, _, _, _, _, _, z⟩ := h.mismatch
  exact z.blocked (ok z.terminal z.outer z.inner z.first z.second)

end FrontierResearch.DomainLists
