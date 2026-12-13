import FrontierResearch.LocalSign

namespace FrontierResearch.SignedRules
open RuleRoute FiniteTable
universe u
variable {S : Type u} {P : Spec S} {T : Table S} {Γ : List (Tm S)} {m A : Tm S}
  {r : S → Nat} {c : S → Bool} {s t : S} {b : Bool}

private theorem enlarge (e : In T P) (h : R T.spec Γ m A) : R P Γ m A := by
  induction h with
  | ax a => exact .ax (e.1 a)
  | start _ i => exact .start i
  | wk _ _ i j => exact .wk i j
  | prod _ _ g i j => exact .prod i j (e.2 g)
  | abs _ _ i j => exact .abs i j
  | app _ _ i j => exact .app i j
  | conv bad => cases bad
  | reduce _ _ u i => exact .reduce rfl i u

/-- It suffices to check one table supporting the judgment. -/
theorem supported (e : In T P) (ok : Signed T.spec) (h : D T.spec Γ m A) :
    Final P Γ m A := by
  rcases LocalSign.table ok Γ m A h with g | ⟨X, q, z, w, k⟩
  · exact .inl (enlarge e g)
  · exact .inr ⟨X, q, enlarge e z, enlarge e w, k⟩

/-- Every supporting table of a failing judgment contains such a walk. -/
theorem obstruction (e : In T P) (h : D T.spec Γ m A) (bad : ¬ Final P Γ m A) :
    ∃ s, Path T.spec s s true := by
  apply Classical.byContradiction
  intro n
  exact bad (supported e (fun s w => n ⟨s,w⟩) h)

/-- No restriction on axioms or the number of rules or sorts. -/
theorem postponement (ok : Signed P) : EP P := by
  intro Γ m A h
  obtain ⟨T, e, g⟩ := support h
  exact supported e (ok.restrict e) g

/-- A fall in rank permits either colour. At equal rank only
    the domain changes colour. -/
def Ranked (P : Spec S) (r : S → Nat) (c : S → Bool) :=
  ∀ ⦃p q v⦄, P.rule p q v → r p ≤ r v ∧ r q ≤ r v ∧
    (r p = r v → c p ≠ c v) ∧ (r q = r v → c q = c v)

private theorem opposite {x y z : Bool} (h : x ≠ (y ^^ z)) : x = (y ^^ !z) := by
  cases x <;> cases y <;> cases z <;> first | rfl | exact (h rfl).elim

theorem track (k : Ranked P r c) (w : Path P s t b) :
    r t ≤ r s ∧ (r t = r s → c t = (c s ^^ b)) := by
  induction w with
  | nil => exact ⟨Nat.le_refl _, fun _ => by simp⟩
  | @dom p q v d _ h i =>
    obtain ⟨l, _, f, _⟩ := k h
    refine ⟨Nat.le_trans l i.1, ?_⟩
    intro e
    have a : r p = r v := Nat.le_antisymm l (e.symm ▸ i.1)
    have n := f a
    rw [i.2 (a.symm.trans e)] at n
    exact opposite n
  | cod _ h i =>
    obtain ⟨_, l, _, f⟩ := k h
    refine ⟨Nat.le_trans l i.1, ?_⟩
    intro e
    have a := Nat.le_antisymm l (e.symm ▸ i.1)
    exact (f a).trans (i.2 (a.symm.trans e))

theorem signed (k : Ranked P r c) : Signed P := by
  intro s h
  have g := (track k h).2 rfl
  cases v : c s <;> simp [v] at g

theorem ranked (k : Ranked P r c) : EP P := postponement (signed k)

end FrontierResearch.SignedRules
