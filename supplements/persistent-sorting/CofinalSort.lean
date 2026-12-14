import FrontierResearch.LambdaInputCriterion
import FrontierResearch.PairedSort
import FrontierResearch.SortTransfer
import FrontierResearch.HeadFrame

namespace FrontierResearch.CofinalSort
open Tm Regular Uniqueness SortPaths LambdaInput PairedSort
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {m n X Y A B V : Tm S} {a b c d p q s : S}

/-- The requested D sort never occurs in R, even though R sortings persist. -/
structure Gap (P : Spec S) (Γ : List (Tm S)) (m : Tm S) (q : S) : Prop where
  need : D P Γ m (sort q)
  persist : Cofinal P Γ m
  lost : ∀ ⦃v⦄, Red m v → ¬ R P Γ v (sort q)

theorem Gap.red (g : Gap P Γ m q) (r : Red m n) : Gap P Γ n q :=
  ⟨Subject.reduction g.need r, g.persist.red r, fun _ v => g.lost (r.trans v)⟩

theorem Gap.head (g : Gap P Γ m q) : HeadFrame.Ready m := by
  obtain ⟨v, p, r, w⟩ := g.persist .refl
  rcases SortWitness.alternatives (Subject.sound w) (Subject.reduction g.need r) with
      e | ⟨_, h⟩ | ⟨_, _, h⟩
  · exact (g.lost r (e ▸ w)).elim
  · exact (g.lost (r.trans h) (Companion.sortAt (valid w) g.need (.red (r.trans h)))).elim
  · exact HeadFrame.readyOf (WeakHead.standard (r.trans h))

/-- Only the declared type of the newest variable is reduced.
    The R typing travels in the opposite direction. -/
theorem back (a' : R P Γ A (sort a)) (r : Red A X)
    (z : R P (X :: Γ) B (sort b)) : R P (A :: Γ) B (sort b) := by
  have e : MapTo P .only (X :: Γ) (A :: Γ) var := by
    refine ⟨(valid a').extend a', ?_⟩
    intro i U k
    rw [sub_id]
    cases k with
    | zero => exact .reduce rfl (.start a') (r.ren _)
    | succ h => exact .wk ((valid a').vars h) a'
  simpa only [sub_id] using transport z e

theorem forward (a' : D P Γ A (sort a)) (r : Red A X)
    (z : D P (A :: Γ) B (sort b)) : D P (X :: Γ) B (sort b) := by
  have x := Subject.reduction a' r
  have e : MapTo P .ordinary (A :: Γ) (X :: Γ) var := by
    refine ⟨(valid x).extend x, ?_⟩
    intro i U k
    rw [sub_id]
    cases k with
    | zero => exact .conv rfl (.start x) (.wk a' x) (.symm (.red (r.ren _)))
    | succ h => exact .wk ((valid x).vars h) x
  simpa only [sub_id] using transport z e

theorem left (h : Cofinal P Γ (pi A B)) : Cofinal P Γ A := by
  intro X r
  obtain ⟨_, _, w, v⟩ := h (.pi r .refl)
  obtain ⟨_, _, rfl, l, _⟩ := w.pi_inv
  obtain ⟨_, t⟩ := domain v
  exact ⟨_, _, l, t⟩

theorem right (h : Cofinal P Γ (pi A B)) (x : R P Γ X (sort c))
    (r : Red A X) : Cofinal P (X :: Γ) B := by
  intro Y u
  obtain ⟨_, _, w, v⟩ := h (.pi r u)
  obtain ⟨_, _, rfl, l, k⟩ := w.pi_inv
  obtain ⟨_, t⟩ := codomain v
  exact ⟨_, _, k, back x l t⟩

/-- Take the left premise if its requested sort is lost. Otherwise
    use a repaired domain and keep the body literally unchanged. -/
inductive Move (P : Spec S) (Γ : List (Tm S)) (m : Tm S) (q : S) :
    List (Tm S) → Tm S → S → Prop where
  | dom {A B : Tm S} {c d : S} :
      TwinStream.Head m (pi A B) → D P Γ A (sort c) → D P (A :: Γ) B (sort d) →
      P.rule c d q → Gap P Γ A c → Move P Γ m q Γ A c
  | cod {A B X : Tm S} {c d : S} :
      TwinStream.Head m (pi A B) → D P Γ A (sort c) → D P (A :: Γ) B (sort d) →
      P.rule c d q → Red A X → R P Γ X (sort c) → Gap P (X :: Γ) B d →
      Move P Γ m q (X :: Γ) B d

theorem Gap.move (g : Gap P Γ m q) : ∃ Δ v s, Move P Γ m q Δ v s := by
  obtain ⟨A, B, h⟩ := g.head
  have u := g.red h.red
  cases view u.need with
  | prod x y z e =>
    cases sortEq e
    rename_i c d
    by_cases k : Repaired P Γ A c
    · obtain ⟨X, r, w⟩ := k
      exact ⟨_, _, _, .cod h x y z r w ⟨forward x r y, right u.persist w r,
        fun _ b t => u.lost (.pi r b) (.prod w t z)⟩⟩
    · exact ⟨_, _, _, .dom h x y z
        ⟨x, left u.persist, fun _ r w => k ⟨_, r, w⟩⟩⟩

/-- These tests on a pair follow from a missing sort at every reduct.
    The terminal diagonal is a genuine failure, not merely reachable. -/
structure Mark (P : Spec S) (p q : S) : Prop where
  ne : p ≠ q
  pair : Joint P p q
  route : SortTransfer.Route P (SortTransfer.Start P) p q
  diag : ∃ s, PairedSort.Path P p q s ∧ Failure P s

theorem Gap.mark (g : Gap P Γ m q) (r : R P Γ m (sort p)) : Mark P p q := by
  have d := Subject.sound r
  exact ⟨fun e => g.lost .refl (e ▸ r), joint d g.need (.red .refl),
    SortTransfer.toRules (SortTransfer.trace r .refl g.need (g.lost .refl)),
    diagonal (valid r) d g.need (.red .refl) (by rintro ⟨_, l, w⟩; exact g.lost l w)⟩

/-- Two actual formations, one with an R output and one with the D output.
    The second alternative uses a separate repaired domain at c. -/
inductive Edge (P : Spec S) (p q : S) : S → S → Prop
  | dom {a b c d : S} : P.rule a b p → P.rule c d q → Joint P a c → Joint P b d →
      ¬ P.rule a b q → Edge P p q a c
  | cod {a b c d : S} : P.rule a b p → P.rule c d q → Joint P a c → Joint P b d →
      ¬ P.rule a b q → ¬ P.rule c b q → Edge P p q b d

/-- Count selected vertices whose requested sort is possible on an application. -/
inductive Walk (P : Spec S) : S → S → Nat → Prop
  | stop {p q : S} : Mark P p q → Walk P p q 0
  | next {p q u v : S} {n : Nat} : Mark P p q → Edge P p q u v →
      Walk P u v n → Walk P p q n
  | tick {p q u v : S} {n : Nat} : Mark P p q → Edge P p q u v →
      Active P q → Walk P u v n → Walk P p q (n+1)

/-- One cutoff works simultaneously for every R sorting below it. -/
def Forces (P : Spec S) (Γ : List (Tm S)) (m : Tm S) (q : S) (k : Nat) :=
  ∃ x, Red m x ∧ ∀ ⦃v p⦄, Red x v → R P Γ v (sort p) → Walk P p q k

variable {k l : Nat} {Δ : List (Tm S)}

theorem Gap.liftWalk (g : Gap P Γ m q) (h : Move P Γ m q Δ n s)
    (child : Forces P Δ n s k) (count : l = k ∨ (Active P q ∧ l = k+1)) :
    Forces P Γ m q l := by
  obtain ⟨v, r, ih⟩ := child
  have cons : ∀ {p t}, Mark P p q → Edge P p q t s → Walk P t s k → Walk P p q l := by
    intro p t a' b' w
    rcases count with rfl | ⟨act, rfl⟩
    · exact .next a' b' w
    · exact .tick a' b' act w
  cases h with
  | dom w x y z _ =>
    have path := w.red.trans (.pi r .refl)
    refine ⟨_, path, ?_⟩
    intro U p f e
    have t := g.red (path.trans f)
    have mark := t.mark e
    obtain ⟨_, _, rfl, left', right'⟩ := f.pi_inv
    obtain ⟨_, _, i, j, h⟩ := Pair.form e
    have d' := forward x (r.trans left') y
    exact cons mark (.dom h z
      (joint (Subject.sound i) x (.symm (.red (r.trans left'))))
      (joint (Subject.sound j) d' (.symm (.red right')))
      (fun u => t.lost .refl (.prod i j u))) (ih left' i)
  | cod w x y z reach typed _ =>
    have path := w.red.trans (.pi reach r)
    refine ⟨_, path, ?_⟩
    intro U p f e
    have t := g.red (path.trans f)
    have mark := t.mark e
    obtain ⟨_, _, rfl, left', right'⟩ := f.pi_inv
    obtain ⟨_, _, i, j, h⟩ := Pair.form e
    have b' := back typed left' j
    exact cons mark (.cod h z
      (joint (Subject.sound i) x (.symm (.red (reach.trans left'))))
      (joint (Subject.sound b') (forward x reach y) (.symm (.red (r.trans right'))))
      (fun u => t.lost .refl (.prod i j u))
      (fun u => g.lost (path.trans (.pi .refl right')) (.prod typed b' u))) (ih right' b')

theorem Move.gap (h : Move P Γ m q Δ n s) : Gap P Δ n s := by
  cases h with
  | dom _ _ _ _ bad | cod _ _ _ _ _ _ bad => exact bad

/-- Following the first product strictly descends the written syntax
    until a genuine application is encountered. -/
theorem Gap.force (g : Gap P Γ m q) (k : Nat) : Forces P Γ m q k := by
  induction k generalizing Γ m q with
  | zero => exact ⟨_, .refl, fun _ _ r e => .stop ((g.red r).mark e)⟩
  | succ k ih =>
    induction m generalizing Γ q with
    | var | sort | lam =>
      obtain ⟨_, _, t⟩ := g.head
      cases t with | cons s _ => cases s
    | pi A B i j =>
      obtain ⟨_, _, _, u⟩ := g.move
      apply g.liftWalk u _ (.inl rfl)
      cases u with
      | dom w _ _ _ z =>
        cases w with
        | nil => exact i z
        | cons step _ => cases step
      | cod w _ _ _ _ _ z =>
        cases w with
        | nil => exact j z
        | cons step _ => cases step
    | app =>
      obtain ⟨_, _, _, u⟩ := g.move
      exact g.liftWalk u (ih u.gap) (.inr ⟨active g.need, rfl⟩)

theorem Gap.walk (g : Gap P Γ m q) (k : Nat) :
    ∃ p, Walk P p q k := by
  obtain ⟨_, r, sure⟩ := g.force k
  obtain ⟨_, _, l, w⟩ := g.persist r
  exact ⟨_, sure l w⟩

/-- Signature-only necessary conditions. No typing judgments appear here. -/
structure Possible (P : Spec S) (p q : S) : Prop where
  ne : p ≠ q
  pair : Joint P p q
  route : SortTransfer.Route P (SortTransfer.Start P) p q
  diag : ∃ s, PairedSort.Path P p q s ∧ ¬ FamilyRoute.Inert P s

theorem Mark.possible (m' : Mark P p q) : Possible P p q := by
  obtain ⟨s, h, f⟩ := m'.diag
  exact ⟨m'.ne, m'.pair, m'.route, s, h, f.activeBelow⟩

theorem Walk.possible (w : Walk P p q k) : Possible P p q := by
  cases w with
  | stop z | next z | tick z => exact z.possible

/-- On a finite table try a weakly decreasing rank. Only a step
    from an active requested sort has to pay for a strict decrease. -/
structure Ranking (P : Spec S) where
  rank : S → S → Nat
  top : S → Nat
  bound : ∀ ⦃p q⦄, Possible P p q → rank p q ≤ top q
  down : ∀ ⦃p q a b⦄, Possible P p q → Possible P a b → Edge P p q a b →
    rank a b ≤ rank p q ∧ (Active P q → rank a b < rank p q)

theorem Walk.bound (r : Ranking P) (w : Walk P p q k) : k ≤ r.rank p q := by
  induction w with
  | stop => exact Nat.zero_le _
  | next h e c i => exact Nat.le_trans i (r.down h.possible c.possible e).1
  | tick h e a c i => exact Nat.lt_of_le_of_lt i ((r.down h.possible c.possible e).2 a)

theorem Ranking.exact (r : Ranking P) (d : D P Γ m (sort q)) (c' : Cofinal P Γ m)
    (z : Red m n) : Repaired P Γ n q := by
  apply Classical.byContradiction
  intro bad
  have g : Gap P Γ n q := ⟨Subject.reduction d z, c'.red z, fun _ l u => bad ⟨_, l, u⟩⟩
  obtain ⟨_, w⟩ := g.walk (r.top q + 1)
  exact Nat.not_succ_le_self _ (Nat.le_trans (w.bound r) (r.bound w.possible))

theorem Ranking.noConflict (r : Ranking P) (lo : Nat) : ¬ Conflict P lo := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, d, _, c', lost⟩
  obtain ⟨_, h, v⟩ := r.exact d c' .refl
  exact lost h v

theorem Ranking.cases (r : Ranking P) (lo : Nat) :
    ¬ EP P ↔ Gone P lo ∨ AtLambda P lo :=
  (criterion P lo).trans (or_iff_right (r.noConflict lo))

end FrontierResearch.CofinalSort
