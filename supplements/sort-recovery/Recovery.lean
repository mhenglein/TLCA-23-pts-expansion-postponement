import FrontierResearch.LambdaInputCriterion
import FrontierResearch.SortPaths
import FrontierResearch.ProductHead

/-!
Recover an ordinary sort on the same R-typable subject when jointly possible
sorts have the same outgoing axioms. The proof generalizes C065's literal
product-chain comparison; no reduction of the subject is used.
-/
namespace FrontierResearch.SortRecovery
open Tm Regular Uniqueness SortPaths
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {m a A B X Y T U V : Tm S} {p q s : S}

/-- A jointly possible change of final sort preserves each outgoing axiom.
    The relation is ordered; its symmetric instance gives the reverse change. -/
def AxStable (P : Spec S) : Prop :=
  ∀ {p q s}, Joint P p q → P.ax p s → P.ax q s

theorem ofFunctional (h : Functional P) : AxStable P := by
  have equal : ∀ {p q}, Joint P p q → p = q := by
    intro p q j
    induction j with
    | diag => rfl
    | ax a b => exact h.ax a b
    | prod a b _ _ i j => cases i; cases j; exact h.rule a b
  intro p q s j a
  cases equal j
  exact a

/-- Only the last sort changes. Every product domain is literally unchanged. -/
inductive Tail (p q : S) : Tm S → Tm S → Prop where
  | endAt : Tail p q (sort p) (sort q)
  | next {A B C : Tm S} : Tail p q B C → Tail p q (pi A B) (pi A C)

theorem Tail.sub (h : Tail p q T U) (σ : Nat → Tm S) :
    Tail p q (T.sub σ) (U.sub σ) := by
  induction h generalizing σ with
  | endAt => exact .endAt
  | next _ i => exact .next (i _)

theorem Tail.red (h : Tail p q T U) (r : Red T V) :
    ∃ W, Red U W ∧ Tail p q V W := by
  induction h generalizing V with
  | endAt => cases r.fromSort; exact ⟨_, .refl, .endAt⟩
  | next _ i =>
    obtain ⟨_, _, rfl, l, k⟩ := r.pi_inv
    obtain ⟨_, v, w⟩ := i k
    exact ⟨_, .pi l v, .next w⟩

/-- Reuse every product rule; only the terminal axiom needs transport. -/
theorem Tail.form (h : Tail p q T U) (stable : AxStable P)
    (j : Joint P p q) (d : R P Γ T (sort s)) : R P Γ U (sort s) := by
  induction h generalizing Γ s with
  | endAt =>
    cases view (Subject.sound d) with
    | ax a e =>
      cases sortEq e
      exact (valid d).sorts (stable j a)
  | next _ i =>
    obtain ⟨_, _, a, b, r⟩ := Pair.form d
    exact .prod a (i b) r

/-- Either assignments convert, or a matched chain realizes the new typing. -/
def Compare (P : Spec S) (Γ : List (Tm S)) (m T U : Tm S) : Prop :=
  Conv T U ∨ ∃ p q V, Joint P p q ∧ Tail p q T V ∧ Conv V U ∧ R P Γ m V

theorem Compare.change (h : Compare P Γ m T U) (l : Red T X) (r : Conv U Y) :
    Compare P Γ m X Y := by
  rcases h with c | ⟨p, q, V, j, t, c, w⟩
  · exact .inl ((Conv.red l).symm.trans (c.trans r))
  obtain ⟨_, k, z⟩ := t.red l
  exact .inr ⟨_, _, _, j, z, (Conv.red k).symm.trans (c.trans r), .reduce rfl w k⟩

theorem Compare.ends (h : Compare P Γ m (sort p) (sort q))
    (x : R P Γ m (sort p)) : R P Γ m (sort q) := by
  rcases h with c | ⟨_, _, _, _, t, c, w⟩
  · cases sortEq c; exact x
  cases t
  cases sortEq c
  exact w

theorem Compare.lambda (h : Compare P (A :: Γ) m B U) (stable : AxStable P)
    (d : R P Γ (pi A B) (sort s)) :
    Compare P Γ (lam A m) (pi A B) (pi A U) := by
  rcases h with c | ⟨p, q, V, j, t, c, w⟩
  · exact .inl (piCod _ c)
  exact .inr ⟨_, _, _, j, .next t, piCod _ c,
    .abs w ((Tail.next t).form stable j d)⟩

theorem Compare.apply (h : Compare P Γ m (pi A B) (pi X Y)) (v : R P Γ a A) :
    Compare P Γ (app m a) (B.inst a) (Y.inst a) := by
  rcases h with c | ⟨_, _, _, j, t, c, w⟩
  · exact .inl (convSub (piParts c).2 _)
  cases t with
  | next z =>
    exact .inr ⟨_, _, _, j, z.sub _, convSub (piParts c).2 _, .app w v⟩

private theorem constant (h : R P Γ m T)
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

/-- The structural induction retains actual R domains, including at calls. -/
theorem compare (stable : AxStable P) (x : R P Γ m T) (y : D P Γ m U) :
    Compare P Γ m T U := by
  induction m generalizing Γ T U with
  | var =>
    cases view (Subject.sound x) with
    | varAt i v =>
      cases view y with
      | varAt j w =>
        cases lookupEq i j
        exact .inl (v.symm.trans w)
  | sort =>
    obtain ⟨_, rfl⟩ := constant x (.inl ⟨_, rfl⟩)
    cases view y with
    | ax a c =>
      have z := (valid x).sorts a
      exact .inr ⟨_, _, _, joint (Subject.sound x) (Subject.sound z) (.red .refl),
        .endAt, c, z⟩
  | pi A B i j =>
    obtain ⟨_, rfl⟩ := constant x (.inr ⟨_, _, rfl⟩)
    obtain ⟨_, _, a, b, _⟩ := Pair.form x
    cases view y with
    | prod d e r c =>
      have z := Has.prod ((i a d).ends a) ((j b e).ends b) r
      exact .inr ⟨_, _, _, joint (Subject.sound x) (Subject.sound z) (.red .refl),
        .endAt, c, z⟩
  | lam _ _ _ i =>
    obtain ⟨_, _, l, m, d⟩ := Repair.generation x
    cases view y with
    | abs h _ r => exact ((i m h).lambda stable d).change l r
  | app _ _ i _ =>
    obtain ⟨_, _, f, z, l⟩ := Pair.appInv x
    cases view y with
    | app g _ r => exact ((i f g).apply z).change l r

theorem recoverSort (stable : AxStable P) (x : R P Γ m (sort p))
    (y : D P Γ m (sort q)) : R P Γ m (sort q) :=
  (compare stable x y).ends x

/-- The first assignment need not itself be a sort or have an R formation. -/
theorem exactSort (stable : AxStable P) (x : R P Γ m T)
    (y : D P Γ m (sort q)) : R P Γ m (sort q) := by
  obtain ⟨_, z⟩ := ProductHead.someSort x y
  exact recoverSort stable z y

/-- An existing R typing suffices to recover a reduct of any ordinary type.
    This does not assert that every ordinarily typable subject is R-typable. -/
theorem infer (stable : AxStable P) (x : R P Γ m T) (y : D P Γ m U) :
    Repair.Infer P Γ m U := by
  rcases compare stable x y with c | ⟨_, _, _, _, _, c, w⟩
  · obtain ⟨_, l, r⟩ := c.join
    exact ⟨_, r, .reduce rfl x l⟩
  · obtain ⟨_, l, r⟩ := c.join
    exact ⟨_, r, .reduce rfl w l⟩

theorem noConflict (stable : AxStable P) (lo : Nat) : ¬ LambdaInput.Conflict P lo := by
  rintro ⟨_, _, _, _, _, _, _, _, _, r, d, _, _, bad⟩
  exact bad .refl (exactSort stable r d)

theorem remaining (stable : AxStable P) (lo : Nat) :
    ¬ EP P ↔ LambdaInput.Gone P lo ∨ LambdaInput.AtLambda P lo :=
  (LambdaInput.criterion P lo).trans (or_iff_right (noConflict stable lo))

end FrontierResearch.SortRecovery
