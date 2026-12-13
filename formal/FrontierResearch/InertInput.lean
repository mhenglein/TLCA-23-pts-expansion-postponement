import FrontierResearch.LocalFork
import FrontierResearch.ChangeSubst

namespace FrontierResearch.InertInput
open Tm Regular FamilyRoute DomainTable ContextInput PairWitness
open ContextStep (underOne)
open WeakHead (Step)
open RuleRoute (Reach)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {m n A B b a L X Y T : Tm S} {e q r p i : S}

/-- An expression sorted at an inert sort only reads variables which
    themselves have a sort. The statement also holds under products. -/
theorem support {σ τ : Nat → Tm S} (h : R P Γ B (sort i)) (dead : Inert P i)
    (same : ∀ {k j}, R P Γ (var k) (sort j) → σ k = τ k) :
    B.sub σ = B.sub τ := by
  induction B generalizing Γ i σ τ with
  | var => exact same h
  | sort => rfl
  | app => exact (dead (Reach.refl _ _) (SortPaths.active (Subject.sound h))).elim
  | lam => exact (SortPaths.noLambda (Subject.sound h)).elim
  | pi X Y left right =>
    obtain ⟨_, _, x, y, rule⟩ := Pair.form h
    have u := left x (fun _ v => dead ((show Reach P _ _ from ⟨_, .dom .nil rule⟩).trans v)) same
    have d : Inert P _ := fun _ v => dead ((show Reach P _ _ from ⟨_, .cod .nil rule⟩).trans v)
    simp only [sub, u]
    apply congrArg (pi _)
    apply right y d
    intro k j l
    cases k with
    | zero => rfl
    | succ t =>
      have z : R P Γ (var t) (sort j) := Thin.drop (valid x) l (m := var t) .refl
      exact congrArg (fun v => v.ren Nat.succ) (same z)

/-- If A cannot reach a sort, the newest variable cannot occur here. -/
theorem independent (h : R P (A :: Γ) B (sort i)) (dead : Inert P i)
    (no : ¬ ∃ s, Red A (sort s)) (a : Tm S) :
    B = up (B.inst a) := by
  unfold up inst
  rw [ren_sub]
  calc
    B = B.sub var := (sub_id _).symm
    _ = _ := by
      apply support h dead
      intro k j l
      cases k with
      | zero =>
        have z := (Pair.varInv l .zero).ren Nat.pred
        rw [Thin.lower] at z
        exact (no ⟨j,z⟩).elim
      | succ => rfl

/-- A pending substitution whose conclusion type ignores the binder. -/
def Pending (P : Spec S) (e : S) (Γ : List (Tm S)) (n T : Tm S) :=
  ∃ p A b a L, P.rule p e e ∧ R P Γ A (sort p) ∧ R P Γ a L ∧
    Red A L ∧ n = b.inst a ∧ R P (A :: Γ) b (up T)

theorem root (g : Gate P e q r) (col : Column P e) (test : Test P e q r)
    (d : R P Γ (app (lam A b) a) T) :
    HeadCall.Recover P Γ (b.inst a) ∨ Pending P e Γ (b.inst a) T := by
  obtain ⟨_, _, h, y, t⟩ := Pair.appInv d
  obtain ⟨B, _, path, u, w⟩ := Repair.generation h
  obtain ⟨_, _, eq, l, v⟩ := path.pi_inv
  cases eq
  obtain ⟨p, i, x, f, _⟩ := Pair.form w
  by_cases stop : Inert P p
  · have eq := (bare (Subject.sound x) stop).fixed l
    cases eq
    exact .inl ⟨_, .refl, _, instantiate u y⟩
  by_cases dead : Inert P i
  · by_cases seen : ∃ s, Red A (sort s)
    · obtain ⟨_, j⟩ := seen
      obtain ⟨_, l', z⟩ := ((Conv.red l).symm.trans (.red j)).join
      cases z.fromSort
      obtain ⟨_, _, h'⟩ := ChangeSubst.plug (.tree j .leaf) u (.reduce rfl y l')
      exact .inl ⟨_, .refl, _, h'⟩
    · have z := ((v.sub (single a)).trans t).ren Nat.succ
      have k := independent f dead seen a
      exact .inr ⟨_, A, b, a, _, col.rule stop, x, y, l, rfl,
        .reduce rfl u (k.symm ▸ z)⟩
  have s := (valid f).sorts g.base
  have c : R P Γ (checker e A B) (sort e) :=
    .prod x (.prod f (.wk s f) (col.rule dead)) (col.rule stop)
  have k : R P (checker e A B :: Γ) (var 0) (checker e (up A) (underOne B)) := .start c
  have a' := LocalFork.recover g test (col.rule stop) k (.wk x c) (below u c)
    (.wk w c) (.wk y c) (l.ren Nat.succ)
  unfold up at a'
  rw [← ren_inst] at a'
  exact .inl (ContextForce.drop (valid w) a')

/-- An extra argument can be fed to the old body under the binder.
    Neither the supplied argument nor its assigned type is changed. -/
theorem split (g : Gate P e q r) (col : Column P e) (test : Test P e q r)
    (step : Step m n) (d : R P Γ m T) :
    HeadCall.Recover P Γ n ∨ Pending P e Γ n T := by
  induction step generalizing T with
  | root => exact root g col test d
  | @left f h w s ih =>
    obtain ⟨X, Y, t, y, z⟩ := Pair.appInv d
    rcases ih t with k | ⟨_, A, b, a, _, rule, x, u, l, rfl, v⟩
    · exact .inl (HeadCall.suffix (Subject.reduction (Subject.sound t) s.red) k y)
    right
    refine ⟨_, A, app b (up w), a, _, rule, x, u, l, ?_, ?_⟩
    · change app _ w = app _ ((w.ren Nat.succ).inst a)
      rw [inst_ren_succ]
      rfl
    · have j : R P (A :: Γ) (app b (up w)) (up (Y.inst w)) := by
        unfold up
        rw [ren_inst]
        exact .app v (.wk y x)
      exact .reduce rfl j (z.ren Nat.succ)

private theorem one (s : Step m n) : Erasing.One m n := by
  induction s with
  | root => exact .beta
  | left _ ih => exact .funPos ih

/-- At a sorted head step use Πw:m.e in place of the typed checker.
    The instance below the fork is Πw:n.e, with no sorting assumed. -/
theorem sortedStep (g : Gate P e q r) (col : Column P e) (test : Test P e q r)
    (step : Step m n) (d : R P Γ m (sort i)) : HeadCall.Recover P Γ n := by
  have live : ¬ Inert P i := by
    intro dead
    apply dead (Reach.refl _ _)
    cases step <;> exact SortPaths.active (Subject.sound d)
  rcases split g col test step d with k | ⟨_, A, b, a, _, rule, x, y, l, rfl, v⟩
  · exact k
  have z := (valid d).sorts g.base
  have s := (valid v).sorts g.base
  have w : R P Γ (pi m (sort e)) (sort e) := .prod d (.wk z d) (col.rule live)
  have t : R P (A :: Γ) (pi b (sort e)) (sort e) := .prod v (.wk s v) (col.rule live)
  have old : R P Γ (box e (pi m (sort e))) (sort q) := .prod z (.wk w z) g.other
  have f := Has.abs (.prod s (.wk t s) g.self) (.prod x s rule)
  have u : R P Γ (hide e A (pi b (sort e)) a) (sort e) :=
    .app (B := sort e) (.reduce rfl f (.pi l .refl)) y
  have j : Erasing.One (pi m (sort e)) ((pi b (sort e)).inst a) := .dom (one step)
  obtain ⟨_, path, ok⟩ := (fork g old u j.red).mp (test old u j)
  change Red (pi (b.inst a) (sort e)) _ at path
  obtain ⟨_, _, rfl, r, _⟩ := path.pi_inv
  obtain ⟨_, _, answer, _, _⟩ := Pair.form ok
  exact ⟨_, r, _, answer⟩

/-- Retain the possibility of exposing a product while repairing the
    head step. A common reduct of a product still has product form. -/
theorem body (g : Gate P e q r) (col : Column P e) (test : Test P e q r) :
    ProductHead.Test P := by
  intro Γ f a T A B d r
  let G := fun m => HeadCall.CanType P Γ m ∧ ∃ X Y, Red m (pi X Y)
  have progress : ∀ {m n}, G m → Step m n → ∃ v, Red n v ∧ G v := by
    rintro m n ⟨⟨_, h⟩, X, Y, l⟩ step
    obtain ⟨_, t⟩ := ProductHead.input h l
    obtain ⟨v, k, w⟩ := sortedStep g col test step t
    obtain ⟨_, u, z⟩ := ((Conv.red l).symm.trans (.red (step.red.trans k))).join
    obtain ⟨_, _, rfl, _⟩ := u.pi_inv
    exact ⟨v, k, w, _, _, z⟩
  obtain ⟨_, _, path, ⟨_, p⟩, _⟩ := WeakHead.finish (G := G)
    (WeakHead.standard r) progress .refl ⟨⟨_, d⟩, _, _, r⟩
  obtain ⟨_, b⟩ := codomain p
  exact ⟨_, _, _, path, b⟩

theorem criterion (g : Gate P e q r) (col : Column P e) : EP P ↔ Test P e q r :=
  ⟨necessary g, fun test => (DomainTable.body col).mpr (body g col test)⟩

namespace Example

/-- Two old sorts, with e:e and e:i. The old rules all have domain
    input e and result e. Extend by the two sorts of the fork. -/
def base : Spec Bool where
  ax p _ := p = true
  rule p _ t := p = true ∧ t = true

abbrev table := PairWitness.extend base true
abbrev E := old true
abbrev I := old false

private theorem isolated {s : Larger Bool}
    (d : ∀ x y, ¬ table.rule x y s) (a : ¬ SortPaths.Active table s) :
    Inert table s := by
  rintro t ⟨_, p⟩
  have eq : t = s := by
    induction p with
    | nil => rfl
    | dom _ u ih | cod _ u ih =>
      rw [ih] at u
      exact (d _ _ u).elim
  exact eq ▸ a

private theorem inertR : Inert table testSort := by
  apply isolated
  · rintro (_ | (_ | p)) (_ | (_ | j)) h <;> cases h
  · rintro ⟨x, y, z, h, w⟩
    cases y with
    | none =>
      rcases x with _ | (_ | p) <;> rcases z with _ | (_ | t) <;> cases w
    | some => cases h

private theorem inertI : Inert table I := by
  apply isolated
  · rintro (_ | (_ | p)) (_ | (_ | t)) h <;>
      simp [table, PairWitness.extend, base, I, old] at h
  · rintro ⟨_, (_ | (_ | p)), _, h, _⟩ <;>
      simp [table, PairWitness.extend, base, I, old] at h

/-- I really is used to form a product, though (I,E,E) is absent. -/
theorem strict :
    Gate table E last testSort ∧ Column table E ∧
    table.rule E I E ∧ ¬ table.rule I E E ∧
    R table [] (sort E) (sort I) ∧ R table [] (pi (sort E) (sort E)) (sort E) := by
  have x : R table [] (sort E) (sort E) := .ax rfl
  have y : R table [] (sort E) (sort I) := .ax rfl
  have rule : table.rule E I E := ⟨rfl, rfl⟩
  refine ⟨gate (P := base) rfl ⟨rfl,rfl⟩, ⟨rfl, ?_⟩, rule, ?_, y, .prod x (.wk y x) rule⟩
  · rintro (_ | (_ | (_ | _))) h
    · exact (h inertR).elim
    · exact ⟨rfl,rfl⟩
    · exact (h inertI).elim
    · exact ⟨rfl,rfl⟩
  · intro u
    cases u.1

end Example

end FrontierResearch.InertInput
