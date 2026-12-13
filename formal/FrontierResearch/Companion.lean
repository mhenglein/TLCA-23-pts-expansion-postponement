import FrontierResearch.Pair

namespace FrontierResearch.Companion
open Tm Regular Uniqueness Subject Repair
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {m T V : Tm S} {q : S}

def HasOne (P : Spec S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∃ U, R P Γ m U ∧ Conv T U ∧ ((∃ s, U = sort s) ∨ ∃ s, R P Γ U (sort s))

theorem sortAt (v : Valid P .only Γ) {u : S} (d : D P Γ V (sort q))
    (p : Conv V (sort u)) : R P Γ (sort u) (sort q) := by
  obtain ⟨_, l, r⟩ := p.join
  rw [r.fromSort] at l
  cases view (Subject.reduction d l) with
  | ax rule c => cases sortEq c; exact v.sorts rule

theorem sorted (g : HasOne P Γ m T) (d : D P Γ V (sort q)) (p : Conv V T) :
    ∃ U s, R P Γ m U ∧ Conv V U ∧ R P Γ U (sort s) := by
  obtain ⟨U, h, r, t⟩ := g
  have c := p.trans r
  rcases t with ⟨u, rfl⟩ | ⟨s, w⟩
  · exact ⟨_, _, h, c, sortAt (valid h) d c⟩
  · exact ⟨_, _, h, c, w⟩

/-- No exact correctness assertion for an arbitrarily reduced type.
    The application step needs the test only on two fresh variables. -/
theorem obtainOne (test : Pair.Test P) (h : R P Γ m T) : HasOne P Γ m T := by
  induction h with
  | ax r => exact ⟨_, .ax r, .red .refl, .inl ⟨_, rfl⟩⟩
  | start a => exact ⟨_, .start a, .red .refl, .inr ⟨_, .wk a a⟩⟩
  | wk _ a ih =>
    obtain ⟨_, g, c, k⟩ := ih
    refine ⟨_, .wk g a, Spines.convRen c _, ?_⟩
    rcases k with ⟨_, rfl⟩ | ⟨_, w⟩
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, .wk w a⟩
  | prod a b r => exact ⟨_, .prod a b r, .red .refl, .inl ⟨_, rfl⟩⟩
  | abs b p => exact ⟨_, .abs b p, .red .refl, .inr ⟨_, p⟩⟩
  | app f _ i j =>
    rcases regular (sound f) with ⟨_, bad⟩ | ⟨_, d⟩
    · cases bad
    obtain ⟨_, a⟩ := domain d
    obtain ⟨_, _, g, p, w⟩ := sorted i d (.red .refl)
    obtain ⟨_, _, k, q, u⟩ := sorted j a (.red .refl)
    obtain ⟨_, _, t, z, c⟩ := Pair.application test w u g k p q
    exact ⟨_, t, c, .inr ⟨_, z⟩⟩
  | conv bad => cases bad
  | reduce _ _ p i =>
    obtain ⟨_, g, r, k⟩ := i
    exact ⟨_, g, (Conv.red p).symm.trans r, k⟩

/-- A mismatch can be repaired by moving the type of the body down
    until a suitable sort is available. No reductions of the body. -/
def Fit (P : Spec S) :=
  ∀ {Γ b U V p q s t}, R P Γ b U → R P Γ U (sort p) → R P Γ V (sort q) →
    Conv V U → P.rule s q t →
    ∃ E r u, Red U E ∧ R P Γ E (sort r) ∧ P.rule s r u

theorem sufficient (test : Pair.Test P) (fit : Fit P) : EP P := by
  apply Repair.criterion.mpr
  intro Γ A b B C s _ _ g r h
  obtain ⟨_, _, a, d, rule⟩ := Pair.form h
  obtain ⟨U, _, k, c, w⟩ := sorted (obtainOne test g) (sound d) (.red r)
  obtain ⟨E, _, _, e, y, u⟩ := fit k w d c rule
  exact ⟨E, _, c.trans (.red e), .reduce rfl k e, .prod a y u⟩

theorem functional (fn : Functional P) : EP P ↔ Pair.Test P := by
  refine ⟨Pair.necessary, fun test => sufficient test ?_⟩
  intro Γ b U V p q s t _ w d c rule
  cases sameSort fn (sound d) (sound w) c
  exact ⟨_, _, _, .refl, w, rule⟩

theorem total (prod : Products P) : EP P ↔ Pair.Test P := by
  refine ⟨Pair.necessary, fun test => sufficient test ?_⟩
  intro Γ b U V p q s t _ w _ _ _
  obtain ⟨_, r⟩ := prod s p
  exact ⟨_, _, _, .refl, w, r⟩

end FrontierResearch.Companion
