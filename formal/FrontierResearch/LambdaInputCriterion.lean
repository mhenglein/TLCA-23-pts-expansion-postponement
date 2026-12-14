import FrontierResearch.LambdaInputSite

namespace FrontierResearch.LambdaInput
open Tm Regular Uniqueness FinitePlan RequestSupport LocalBodies FailedReturn
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A b B m C T f a : Tm S} {i j k n lo : Nat} {p q t : S} {τ : Nat → Nat}

variable {x : Node S}

/-- An R-sorted precursor, followed by a loss at every sort. -/
def Gone (P : Spec S) (lo : Nat) :=
  ∃ Γ W C b q, lo < (Γ : List (Tm S)).length ∧
    R P Γ W (sort q) ∧ Red W C ∧ R P Γ b C ∧ NoNormal C ∧
    ∀ ⦃V⦄, Red C V → ∀ s, ¬ R P Γ V (sort s)

/-- Sort disagreement on an inhabited nonnormalizing product. -/
def Conflict (P : Spec S) (lo : Nat) :=
  ∃ Γ A B b t q, lo < (Γ : List (Tm S)).length ∧ t ≠ q ∧
    R P Γ b (pi A B) ∧ R P Γ (pi A B) (sort t) ∧
    D P Γ (pi A B) (sort q) ∧ NoNormal (pi A B) ∧ Cofinal P Γ (pi A B) ∧
    ∀ ⦃V⦄, Red (pi A B) V → ¬ R P Γ V (sort q)

/-- Only a normal lambda in a normal application is tested. Normality
    is required at a reduct of its result, not at the product type. -/
def AtLambda (P : Spec S) (lo : Nat) :=
  ∃ Γ f L u A B s N, lo < (Γ : List (Tm S)).length ∧ NF (app f (lam L u)) ∧
    R P Γ f (pi A B) ∧ R P Γ (lam L u) A ∧ R P Γ (pi A B) (sort s) ∧
    Cofinal P Γ (pi A B) ∧ Red (B.inst (lam L u)) N ∧ NF N ∧
    ∀ t, ¬ R P Γ N (sort t)

theorem mismatch (hi : lo < Γ.length) (y : R P Γ b C) (d : D P Γ C (sort q))
    (no : ∀ ⦃V⦄, Red C V → ¬ R P Γ V (sort q)) (c : Cofinal P Γ C) :
    Conflict P lo := by
  have nn : NoNormal C := by
    intro V r nf
    obtain ⟨_, _, u, v⟩ := c r
    cases nf.frozen u
    exact no r (nf.retype v (Subject.reduction d r))
  obtain ⟨_, _, z, a'⟩ := c .refl
  rcases SortWitness.alternatives (Subject.sound a') (Subject.reduction d z) with
      eq | ⟨_, u⟩ | ⟨_, _, u⟩
  · cases eq
    exact False.elim (no z a')
  · have e := z.trans u
    exact False.elim (no e (Companion.sortAt (valid y) d (.red e)))
  · obtain ⟨_, t, r, v⟩ := c (z.trans u)
    obtain ⟨_, _, rfl, _, _⟩ := r.pi_inv
    have g := (z.trans u).trans r
    exact ⟨_, _, _, _, t, q, hi, fun e => no g (e ▸ v), .reduce rfl y g, v,
      Subject.reduction d g, fun _ h => nn (g.trans h), c.red g, fun _ h => no (g.trans h)⟩

theorem loss (h : ¬ Cofinal P Γ m) :
    ∃ V, Red m V ∧ ∀ ⦃U⦄, Red V U → ∀ s, ¬ R P Γ U (sort s) := by
  apply Classical.byContradiction
  intro g
  apply h
  intro V r
  exact Classical.byContradiction fun no => g ⟨_, r, fun _ d s w => no ⟨_, s, d, w⟩⟩

theorem Prefix.normal (z : Prefix m b) (h : NF b) : NF m := by
  induction z with
  | here => exact h
  | step _ ih => cases h; exact ih (by assumption)

theorem LossAt.split (l : LossAt P Γ b) (nf : NF b) (hi : lo < Γ.length) :
    Gone P lo ∨ AtLambda P lo := by
  obtain ⟨_, _, _, _, _, _, _, g, _, f', a', p', c, w, bad⟩ := l
  obtain ⟨V, r, no⟩ := loss bad
  by_cases v : ∃ N, Red V N ∧ NF N
  · obtain ⟨_, d, n'⟩ := v
    exact .inr ⟨_, _, _, _, _, _, _, _, hi, g.normal nf, f', a', p', c, r.trans d, n', no d⟩
  · exact .inl ⟨_, _, _, _, _, hi, w, r, .reduce rfl (.app f' a') r,
      fun _ d n' => v ⟨_, d, n'⟩, no⟩

theorem necessary (bad : ¬ EP P) (lo : Nat) :
    Conflict P lo ∨ Gone P lo ∨ AtLambda P lo := by
  obtain ⟨x, c, hi⟩ := start bad lo
  obtain ⟨n, ⟨y, k, h, o, e, big⟩, least⟩ :=
    minimal (X := Bad P) (lo := lo) (n := x.ctx.length) ⟨x, 0, c, oldZero _, by omega, hi⟩
  by_cases u : ∃ v, Red y.term v ∧ NF v
  · obtain ⟨m, r, nf⟩ := u
    obtain ⟨Δ, j, b, C, q, _, _, s, w, ok, eq, tr, _⟩ :=
      extract (Γ := y.ctx) (p := y.level) (h r) nf (o.red r)
    obtain ⟨lt, len⟩ := s.depth
    have deep := Nat.lt_trans big lt
    by_cases co : Cofinal P Δ C
    · exact .inl (mismatch deep w.body w.sorted w.blocked co)
    · have a' := s.normal nf
      have l := spine (n := n) least deep (by omega) ok eq tr w.body a' co
      exact .inr (l.split a' deep)
  · obtain ⟨_, _, w, d, z, _⟩ := h .refl
    by_cases co : Cofinal P y.ctx y.term
    · exact .inl (mismatch big z (data (h .refl)).1 (fun _ r => (data (h r)).2.2) co)
    · obtain ⟨_, r, no⟩ := loss co
      exact .inr (.inl ⟨_, _, _, _, _, big, w, d.trans r, .reduce rfl z r,
        fun _ v nv => u ⟨_, r.trans v, nv⟩, no⟩)

theorem enough (h : Conflict P lo ∨ Gone P lo ∨ AtLambda P lo) : ¬ EP P := by
  intro ep
  rcases h with
    ⟨_, _, _, _, _, _, _, _, _, _, d, _, _, no⟩ |
    ⟨_, _, _, _, _, _, w, r, _, _, no⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, a', p', _, r, _, no⟩
  · exact no .refl (Repair.exactSort (Repair.drop (ep _ _ _ d)))
  · exact no .refl _ (Repair.exactSort (Repair.drop (ep _ _ _
      (Subject.reduction (Subject.sound w) r))))
  · obtain ⟨s, v⟩ := codomain p'
    have g : R P _ _ (sort s) := instantiate v a'
    exact no s (Repair.exactSort (Repair.drop (ep _ _ _ (Subject.reduction (Subject.sound g) r))))

theorem criterion (P : Spec S) (lo : Nat) :
    ¬ EP P ↔ Conflict P lo ∨ Gone P lo ∨ AtLambda P lo :=
  ⟨fun bad => necessary bad lo, enough⟩

theorem functional (fn : Functional P) (lo : Nat) :
    ¬ EP P ↔ Gone P lo ∨ AtLambda P lo := by
  refine ⟨fun bad => ?_, fun h => enough (.inr h)⟩
  rcases necessary bad lo with ⟨_, _, _, _, _, _, _, ne, _, w, d, _⟩ | h
  · exact False.elim (ne (sameSort fn (Subject.sound w) d (.red .refl)))
  · exact h

end FrontierResearch.LambdaInput
