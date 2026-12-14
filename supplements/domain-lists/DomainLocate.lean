import DomainSite

namespace FrontierResearch.DomainLists
open Tm Regular Uniqueness SortPaths SortRecovery
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m a A B C X Y T U V : Tm S} {p q r s t i j : S} {xs ys : List S}

/- This comparison adapts SortRecovery.compare. The lambda case
   inspects both premises and retains the first failing subterm. -/
theorem constantTerm (h : R P Γ m T)
    (c : (∃ s, m = sort s) ∨ (∃ A B, m = pi A B)) : ∃ s, T = sort s := by
  induction h with
  | ax | prod => exact ⟨_, rfl⟩
  | @wk _ m _ _ _ _ _ i _ =>
    have d : (∃ s, m = sort s) ∨ (∃ A B, m = pi A B) := by
      cases m with
      | sort => exact .inl ⟨_, rfl⟩
      | pi => exact .inr ⟨_, _, rfl⟩
      | _ => rcases c with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h
    obtain ⟨_, rfl⟩ := i d
    exact ⟨_, rfl⟩
  | reduce _ _ l i =>
    obtain ⟨_, rfl⟩ := i c
    exact ⟨_, l.fromSort⟩
  | conv bad => cases bad
  | _ => rcases c with ⟨_, h⟩ | ⟨_, _, h⟩ <;> cases h

theorem locate (x : R P Γ m T) (y : D P Γ m U) (no : ¬ Compare P Γ m T U) : Site P Γ m := by
  induction m generalizing Γ T U with
  | var =>
    cases view (Subject.sound x) with
    | varAt i v =>
      cases view y with
      | varAt j w =>
        cases lookupEq i j
        exact (no (.inl (v.symm.trans w))).elim
  | sort =>
    obtain ⟨_, rfl⟩ := constantTerm x (.inl ⟨_, rfl⟩)
    cases view y with
    | ax a c =>
      have z := (valid x).sorts a
      exact (no (.inr ⟨_, _, _, joint (Subject.sound x) (Subject.sound z) (.red .refl),
        .endAt, c, z⟩)).elim
  | pi A B i j =>
    obtain ⟨_, rfl⟩ := constantTerm x (.inr ⟨_, _, rfl⟩)
    obtain ⟨_, _, a, b, _⟩ := Pair.form x
    cases view y with
    | prod d e r c =>
      apply Classical.byContradiction
      intro n
      have l := Classical.byContradiction (fun h => n (.dom (i a d h)))
      have k := Classical.byContradiction (fun h => n (.cod (j b e h)))
      have z := Has.prod (Compare.ends l a) (Compare.ends k b) r
      exact no (.inr ⟨_, _, _, joint (Subject.sound x) (Subject.sound z) (.red .refl),
        .endAt, c, z⟩)
  | lam A m i j =>
    obtain ⟨_, _, l, d, w⟩ := Repair.generation x
    cases view y with
    | abs u v e =>
      apply Classical.byContradiction
      intro n
      have sameA : ∀ ⦃s t⦄, R P Γ A (sort s) → D P Γ A (sort t) → R P Γ A (sort t) := by
        intro s t x' y'
        have z := Classical.byContradiction (fun h => n (.ann (i x' y' h)))
        exact Compare.ends z x'
      have alt := Classical.byContradiction (fun h => n (.body (j d u h)))
      exact n (.here (critical d w u v sameA alt (fun h => no (h.change l e))))
  | app _ _ i _ =>
    obtain ⟨_, _, f, z, l⟩ := Pair.appInv x
    cases view y with
    | app g _ e => exact .fn (i f g (fun h => no ((h.apply z).change l e)))

theorem ofCompare (z : R P Γ m T) (h : Compare P Γ m T U) : Repair.Infer P Γ m U := by
  rcases h with c | ⟨_, _, _, _, _, c, w⟩
  · obtain ⟨_, l, r⟩ := c.join
    exact ⟨_, r, .reduce rfl z l⟩
  · obtain ⟨_, l, r⟩ := c.join
    exact ⟨_, r, .reduce rfl w l⟩

theorem missing (x : R P Γ m T) (y : D P Γ m U) (no : ¬ Repair.Infer P Γ m U) :
    Site P Γ m :=
  locate x y (fun h => no (ofCompare x h))

theorem infer (ok : CompatibleLists P) (x : R P Γ m T) (y : D P Γ m U) :
    Repair.Infer P Γ m U :=
  Classical.byContradiction (fun no => (missing x y no).incompatible ok)

theorem exactSort (ok : CompatibleLists P) (x : R P Γ m T) (y : D P Γ m (sort t)) :
    R P Γ m (sort t) := Repair.exactSort (infer ok x y)

theorem noConflict (ok : CompatibleLists P) (lo : Nat) : ¬ LambdaInput.Conflict P lo := by
  rintro ⟨_, _, _, _, _, _, _, _, _, r, d, _, _, bad⟩
  exact bad .refl (exactSort ok r d)

theorem remaining (ok : CompatibleLists P) (lo : Nat) :
    ¬ EP P ↔ LambdaInput.Gone P lo ∨ LambdaInput.AtLambda P lo :=
  (LambdaInput.criterion P lo).trans (or_iff_right (noConflict ok lo))

end FrontierResearch.DomainLists
