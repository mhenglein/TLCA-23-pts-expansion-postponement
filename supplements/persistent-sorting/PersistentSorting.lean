import FrontierResearch.Certify
import FrontierResearch.ClosedIdentityControl
import FrontierResearch.LambdaInputCriterion
import FrontierResearch.ClosedReturnFixed
import FrontierResearch.SameSubjectControl

/-! A uniform closed inhabitant of every type at a self-typed sort.
    The last argument of an application with this head can never be erased
    when the first argument is a product. -/

namespace FrontierResearch.PersistentSorting
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {s : S} {D₀ m n A B T v x : Tm S}

namespace Seed
open Loop

-- In the Loop construction put the open result type Z in place of ★
-- at the end of Δ. The handler returns the recursive call directly.
def test (Z : Term) := lam U (arr (diag (var 0)) (Z.ren Nat.succ))
def run (Z c h : Term) := app (app (app c (test Z)) h) (step c)
def handler : Term :=
  lam U (lam (app (sigma (var 0)) (test (var 1)))
    (lam (diag (var 1)) (run (var 3) (var 0) (var 1))))
def allTypes : Term := lam Loop.s (run (var 0) lemmaH handler)

theorem certificate : R Delay.P [] allTypes (pi Loop.s (var 0)) :=
  Certify.sound (k := 32) ⟨fun h => .ax h, fun h => by cases h⟩ rfl

end Seed

def bottom (s : S) : Tm S := Guard.changeSort (fun _ : Unit => s) Seed.allTypes

theorem bottomTyped (ax : P.ax s s) (ru : P.rule s s s) :
    R P [] (bottom s) (pi (sort s) (var 0)) :=
  FiniteTable.translate (Q := P) (fun _ : Unit => s) (fun _ => ax) (fun _ => ru)
    Seed.certificate

open Spines (Stuck)
open WeakHead (Step)
open ExtraArgument.Fixed (NF)

/-- Every reduct has another weak-head contraction, including reducts
    reached by going under binders and reducing arguments first. -/
def Diverges (m : Tm S) := ∀ ⦃n⦄, Red m n → ∃ v, Step n v

theorem Diverges.stuck (h : Diverges m) : Stuck m := by
  intro A b r
  obtain ⟨_, t⟩ := h r
  cases t

theorem Diverges.app (h : Diverges m) (x : Tm S) : Diverges (Tm.app m x) := by
  intro v r
  obtain ⟨_, _, a, _, rfl | ⟨_, _, rfl, _⟩⟩ := Root.fromApp r
  · obtain ⟨_, g⟩ := h a
    exact ⟨_, .left g⟩
  · exact (h.stuck a).elim

theorem Diverges.before (h : Diverges n) (s : Step m n) : Diverges m := by
  intro v r
  rcases WeakHead.project s r with t | ⟨_, u, _⟩
  · exact h t
  · exact ⟨_, u⟩

theorem Diverges.noNormal (h : Diverges m) : FailedReturn.NoNormal m := by
  have no {y z : Tm S} (u : Step y z) : ¬ NF y := by
    induction u with
    | root =>
      intro n
      cases n with | app _ _ k => exact k rfl
    | left _ i =>
      intro n
      cases n with | app f _ _ => exact i f
  intro v r
  obtain ⟨_, t⟩ := h r
  exact no t

/-- A closed function is a lambda or can take a head step. This is
    ordinary generation, with no assumption on the specification. -/
private theorem progress (h : D P [] m (pi A B)) :
    (∃ L b, m = lam L b) ∨ ∃ v, Step m v := by
  induction m generalizing A B with
  | var => cases Uniqueness.view h with | varAt l _ => cases l
  | lam => exact .inl ⟨_, _, rfl⟩
  | sort =>
    cases Uniqueness.view h with
    | ax _ c =>
      obtain ⟨_, r, t⟩ := c.join
      obtain ⟨_, _, rfl, _⟩ := t.pi_inv
      cases r.fromSort
  | pi =>
    cases Uniqueness.view h with
    | prod _ _ _ c =>
      obtain ⟨_, r, t⟩ := c.join
      obtain ⟨_, _, rfl, _⟩ := t.pi_inv
      cases r.fromSort
  | app f x i _ =>
    cases Uniqueness.view h with
    | app g _ _ =>
      rcases i g with ⟨_, _, rfl⟩ | ⟨_, w⟩
      · exact .inr ⟨_, .root⟩
      · exact .inr ⟨_, .left w⟩

/-- At a fresh type variable the result cannot be a lambda. Replacing
    that variable by a product cannot create a lambda at the head. -/
theorem atProduct (d : R P [] D₀ (pi (sort s) (var 0))) (a : P.ax s s)
    (x : R P [] (pi A B) (sort s)) : Diverges (app D₀ (pi A B)) := by
  have v : R P [] (sort s) (sort s) := .ax a
  have g : R P [sort s] (app (D₀.ren Nat.succ) (var 0)) (var 0) :=
    .app (B := var 0) (.wk d v) (.start v)
  have k : Stuck (app (D₀.ren Nat.succ) (var 0)) := by
    intro L b r
    obtain ⟨_, _, _, q, _⟩ :=
      FreshSpine.expose (Subject.sound g) (fun u => u r)
    cases FreshSpine.variableOnly q
  have safe : NeutralImage.SafeMap (single (pi A B)) := by
    rintro (_ | i)
    · intro L b r
      change Red (pi A B) _ at r
      obtain ⟨_, _, eq, _⟩ := r.pi_inv
      cases eq
    · exact FreshSpine.variableStuck _
  have p : R P [] (app D₀ (pi A B)) (pi A B) := .app (B := var 0) d x
  intro n r
  rcases progress (Subject.reduction (Subject.sound p) r) with ⟨_, _, rfl⟩ | h
  · have e := inst_ren_succ D₀ (pi A B)
    rw [← e] at r
    obtain ⟨_, _, j⟩ := NeutralImage.reflect (m := app (D₀.ren Nat.succ) (var 0)) safe r
    exact (k j).elim
  · exact h

end FrontierResearch.PersistentSorting

/-!
A closed type without even a weak-head normal form suffices for the
universal question, and separately for the one-sort system. A witness
does not have to depend on any declaration of its ambient context.
-/

namespace FrontierResearch.PersistentSorting
open Tm Regular HeadCall
open NormalTelescope (system)
universe u
variable {S : Type u} {P : Spec S} {s : S} {Γ : List (Tm S)}
  {W C f x m T : Tm S}

/-- A closed source and target. The fixed inhabitant has the source
    as its type and works at the target by type reduction alone. -/
structure Loss (P : Spec S) (s : S) (W C : Tm S) : Prop where
  typed : R P [] W (sort s)
  path : Red W C
  witness : R P [] (app (bottom s) W) W
  before : Diverges W
  after : Diverges C
  missing : ¬ Recover P [] C

theorem retained (h : Diverges f) (y : Recover P Γ (app f x)) : Recover P Γ x := by
  obtain ⟨_, r, _, d⟩ := y
  obtain ⟨_, _, u, w, rfl | ⟨_, _, rfl, _⟩⟩ := Root.fromApp r
  · obtain ⟨_, _, _, b, _⟩ := Pair.appInv d
    exact ⟨_, w, _, b⟩
  · exact (h.stuck u).elim

theorem Loss.ordinary (l : Loss P s W C) : D P [] C (sort s) :=
  Subject.reduction (Subject.sound l.typed) l.path

/-- Strengthening does not require the inferred assignment to be closed. -/
theorem Loss.unrecoverable (l : Loss P s W C) (v : Valid P .only Γ) :
    ¬ Recover P Γ C := by
  have e : ContextStep.sh C = C := by
    unfold ContextStep.sh
    rw [ren_as_sub]
    exact (NormalTelescope.scope l.ordinary _ var (by intro i h; cases h)).trans (sub_id _)
  induction Γ with
  | nil => exact l.missing
  | cons A Γ ih =>
    obtain ⟨_, u⟩ := ProductHead.previous (v.vars .zero)
    intro t
    apply ih (valid u)
    apply ContextForce.drop (W := A) (valid u)
    rwa [e]

theorem Loss.everywhere (l : Loss P s W C) (v : Valid P .only Γ) :
    R P Γ W (sort s) ∧ R P Γ (app (bottom s) W) C ∧
    FailedReturn.NoNormal C ∧ ∀ ⦃U⦄, Red C U → ∀ t, ¬ R P Γ U (sort t) :=
  ⟨NormalTelescope.anywhere l.typed v,
   .reduce rfl (NormalTelescope.anywhere l.witness v) l.path,
   l.after.noNormal, fun _ r _ d => l.unrecoverable v ⟨_, r, _, d⟩⟩

theorem Loss.gone (l : Loss P s W C) (lo : Nat) : LambdaInput.Gone P lo := by
  have v : ∀ k : Nat, ∃ Γ, Valid P .only Γ ∧ (Γ : List (Tm S)).length = k := by
    intro k
    induction k with
    | zero => exact ⟨_, valid l.typed, rfl⟩
    | succ k i =>
      obtain ⟨Γ, y, u⟩ := i
      exact ⟨_, y.extend (NormalTelescope.anywhere l.typed y), by rw [List.length_cons, u]⟩
  obtain ⟨Γ, y, u⟩ := v (lo + 1)
  obtain ⟨z, b, n, g⟩ := l.everywhere y
  exact ⟨Γ, W, C, _, s, by omega, z, l.path, b, n, g⟩

theorem Loss.refutes (l : Loss P s W C) : ¬ EP P := by
  intro ep
  exact l.missing ⟨_, .refl, _, Repair.exactSort (Repair.drop (ep _ _ _ l.ordinary))⟩

/-- This fixed function has type s → s. Its argument may change at
    will, but no reduction can consume it. -/
def hold (s : S) := app (bottom s) (pi (sort s) (sort s))

theorem holdLoss (ax : P.ax s s) (ru : P.rule s s s)
    (w : R P [] W (sort s)) (r : Red W C) (n : ¬ Recover P [] C) :
    Loss P s (app (hold s) W) (app (hold s) C) := by
  have v : R P [] (sort s) (sort s) := .ax ax
  have p := Has.prod v (.wk v v) ru
  have d := bottomTyped ax ru
  have h := atProduct d ax p
  have u : R P [] (hold s) (pi (sort s) (sort s)) := .app (B := var 0) d p
  have y : R P [] (app (hold s) W) (sort s) := .app (B := sort s) u w
  exact ⟨y, .app .refl r, .app (B := var 0) d y, h.app _, h.app _, fun j => n (retained h j)⟩

/-- Use exactly the fixed closed call of C092 as the retained argument. -/
def FixedLoss (P : Spec S) (s : S) :=
  ∃ m V, ExtraArgument.Fixed.NF m ∧ R P [ClosedReturn.H s] m (sort s) ∧
    let M := app (lam (ClosedReturn.H s) m) (ClosedReturn.identity s)
    Red M V ∧ Loss P s (app (hold s) M) (app (hold s) V)

theorem fixedLoss (r : NormalTelescope.Rules P s) (h : ¬ ClosedReturn.One P s) :
    FixedLoss P s := by
  apply Classical.byContradiction
  intro no
  apply h
  intro m u t V p
  have v := (valid t).sorts r.ax
  obtain ⟨_, _, z, b⟩ := ClosedReturn.fixed r
  have w : R P [] (app (lam (ClosedReturn.H s) m) (ClosedReturn.identity s)) (sort s) :=
    .app (B := sort s) (.abs t (.prod z v (r.rule _))) b
  apply Classical.byContradiction
  intro fail
  refine no ⟨m, V, u, t, p, holdLoss r.ax (r.rule _) w p ?_⟩
  rintro ⟨U, k, _, y⟩
  obtain ⟨a, j⟩ := ProductHead.someSort y (Subject.reduction (Subject.sound w) (p.trans k))
  exact fail ⟨U, a, k, j⟩

theorem FixedLoss.refutes (h : FixedLoss P s) : ¬ EP P := by
  obtain ⟨_, _, _, _, _, l⟩ := h
  exact l.refutes

theorem FixedLoss.gone (h : FixedLoss P s) (lo : Nat) : LambdaInput.Gone P lo := by
  obtain ⟨_, _, _, _, _, l⟩ := h
  exact l.gone lo

theorem universalFixed :
    (¬ ∀ (I : Type u) (H : Spec I), EP H) ↔ FixedLoss system none :=
  ⟨fun h => fixedLoss NormalTelescope.rules (fun g => h (ClosedReturn.universalOne.mpr g)),
    fun h t => h.refutes (NormalTelescope.systemEP t)⟩

theorem singleFixed : (¬ EP Delay.P) ↔ FixedLoss Delay.P () :=
  ⟨fun h => fixedLoss NormalTelescope.starRules (fun g => h (ClosedReturn.singleOne.mpr g)),
   FixedLoss.refutes⟩

theorem universalGone (lo : Nat) :
    (¬ ∀ (I : Type u) (H : Spec I), EP H) ↔ LambdaInput.Gone system lo :=
  ⟨fun h => (universalFixed.mp h).gone lo, fun h t =>
    LambdaInput.enough (.inr (.inl h)) (NormalTelescope.systemEP t)⟩

theorem singleGone (lo : Nat) : (¬ EP Delay.P) ↔ LambdaInput.Gone Delay.P lo :=
  ⟨fun h => (singleFixed.mp h).gone lo, fun h => LambdaInput.enough (.inr (.inl h))⟩

end FrontierResearch.PersistentSorting

/-!
In the fixed system Q the entire loss can be forced at one closed root
contraction, with the identity as argument. At each individual input of
the test, a typing of any reduct suffices to sort the exact contractum.
-/

namespace FrontierResearch.PersistentSorting.SingleStep
open Tm Regular HeadCall OneEntry Label OneEntry.Identity
open PairWitness (up)
universe u
variable {X Y Z A B C W : Term}

def K : Term := pi (sort a) (pi (var 0) (sort a))
def head := app (bottom a) K
def useAt (X Y : Term) := app head (result X Y)
def source (X Y : Term) :=
  app (lam (arrow X Y) (app (up (useAt X Y)) (fnBody X))) (ident X)
def target (X Y : Term) := app (useAt X Y) (after X)

theorem step (X Y : Term) : WeakHead.Step (source X Y) (target X Y) := by
  have h := WeakHead.Step.root (A := arrow X Y)
    (b := app (up (useAt X Y)) (fnBody X)) (a := ident X)
  change WeakHead.Step _ (app ((up _).inst _) ((fnBody X).inst _)) at h
  rwa [rootEq, up, inst_ren_succ] at h

theorem universalTerm : R Q [] (bottom a) (pi (sort a) (var 0)) :=
  bottomTyped Ax.first Rules.self

theorem formation : R Q [] K (sort a) := by
  have v : R Q [] (sort a) (sort a) := .ax Ax.first
  have p := Has.start v
  exact .prod v (.prod p (.wk (.wk v v) p) Rules.self) Rules.self

theorem headTyped : R Q [] head K := .app (B := var 0) universalTerm formation

theorem loops : Diverges head := atProduct universalTerm Ax.first formation

theorem forever (X Y : Term) : Diverges (target X Y) :=
  (loops.app _).app _

theorem run (x : R Q [] X (sort a)) (y : R Q [] Y (sort b)) :
    R Q [] (useAt X Y) (arrow (result X Y) (sort a)) := by
  have s : R Q [X] (sort b) (sort b) := (valid (Has.start x)).sorts Ax.second
  have u : R Q [] (result X Y) (sort a) :=
    .prod x (.prod s (.wk (.wk y x) s) (Rules.keep Rule.inner)) (Rules.keep Rule.outer)
  exact .app (B := pi (var 0) (sort a)) headTyped u

theorem input (x : R Q [] X (sort a)) (y : R Q [] Y (sort b)) (c : Conv X Y) :
    R Q [] (source X Y) (sort a) := by
  have d : R Q [] (arrow X Y) (sort a) := .prod x (.wk y x) (Rules.keep Rule.outer)
  have body : R Q [arrow X Y] (fnBody X) (up (result X Y)) := by
    obtain ⟨_, _, t, m, _⟩ := Repair.generation (function x y)
    obtain ⟨_, _, eq, _, r⟩ := t.pi_inv
    cases eq
    exact .reduce rfl m r
  have k := Has.wk (run x y) d
  change R Q _ _ (up (arrow (result X Y) (sort a))) at k
  rw [above] at k
  have z : R Q [arrow X Y] (app (up (useAt X Y)) (fnBody X)) (sort a) :=
    applyArrow k body
  have h := Has.abs z (Has.prod d ((valid z).sorts Ax.first) Rules.self)
  obtain ⟨_, p, q⟩ := c.join
  exact .app (B := sort a) (.reduce rfl h (.pi (.pi .refl (q.ren Nat.succ)) .refl))
    (.reduce rfl (identity x) (.pi .refl (p.ren Nat.succ)))

/-- An arbitrary typing of an arbitrary reduct still contains a typing
    of a reduct of the last argument. No source premise is needed. -/
theorem readBack (h : Recover Q [] (target X Y)) : Answer X :=
  extract (retained (loops.app _) h)

/-- If Z is the supplied reduct, H has type X → b → Z. Only
    the assigned types are reduced when joining Z with Y. -/
theorem exactTarget (x : R Q [] X (sort a)) (y : R Q [] Y (sort b)) (c : Conv X Y)
    (h : Answer X) : R Q [] (target X Y) (sort a) := by
  obtain ⟨Z, p, z⟩ := h
  have s : R Q [X] (sort b) (sort b) := (valid (Has.start x)).sorts Ax.second
  have m := Has.reduce rfl
    (applyArrow (identity (Has.wk (Has.wk x x) s)) (Has.wk (Has.start x) s))
    ((p.ren Nat.succ).ren Nat.succ)
  have t : R Q [] (after X) (result X Z) :=
    .abs (.abs m (.prod s (.wk (.wk z x) s) (Rules.keep Rule.inner)))
      (.prod x (.prod s (.wk (.wk z x) s) (Rules.keep Rule.inner)) (Rules.keep Rule.outer))
  obtain ⟨_, u, v⟩ := (c.symm.trans (.red p)).join
  exact .app (B := sort a)
    (.reduce rfl (run x y) (.pi (.pi .refl (.pi .refl ((u.ren _).ren _))) .refl))
    (.reduce rfl t (.pi .refl (.pi .refl ((v.ren _).ren _))))

theorem pointwise (x : R Q [] X (sort a)) (y : R Q [] Y (sort b)) (c : Conv X Y) :
    Recover Q [] (target X Y) ↔ R Q [] (target X Y) (sort a) :=
  ⟨fun h => exactTarget x y c (readBack h), fun t => ⟨_, .refl, _, t⟩⟩

theorem lossIff (x : R Q [] X (sort a)) (y : R Q [] Y (sort b)) (c : Conv X Y) :
    Loss Q a (source X Y) (target X Y) ↔ ¬ Answer X := by
  have w := input x y c
  have k := step X Y
  exact ⟨fun l h => l.missing ⟨_, .refl, _, exactTarget x y c h⟩, fun h =>
    ⟨w, k.red, .app (B := var 0) universalTerm w, (forever X Y).before k, forever X Y,
      fun t => h (readBack t)⟩⟩

/-- Both varying annotations can be restricted to the two incomparable
    products of C065. Q is the fixed extension of C064. -/
def Obstruction :=
  ∃ A B C W, Square A B C W ∧ ¬ Red (pi A B) (pi A C) ∧ ¬ Red (pi A C) (pi A B) ∧
    Loss Q a (source (pi A B) (pi A C)) (target (pi A B) (pi A C))

theorem criterion :
    (¬ ∀ (I : Type u) (H : Spec I), EP H) ↔ Obstruction := by
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    apply OneEntry.Identity.restrictedCriterion.mpr
    intro A B C W d w
    have x := OneEntry.Identity.extend d.first
    have y := OneEntry.Identity.extend d.second
    by_cases l : Red (pi A B) (pi A C)
    · exact ⟨_, .refl, forward w l⟩
    by_cases r : Red (pi A C) (pi A B)
    · exact ⟨_, .refl, (Same.reverse w y r).2⟩
    apply Classical.byContradiction
    intro missing
    exact no ⟨_, _, _, _, d, l, r, (lossIff x y d.conv).mpr
      (fun ans => missing ((OneEntry.Identity.pointwise x).mpr ans))⟩
  · rintro ⟨_, _, _, _, _, _, _, l⟩ p
    exact l.refutes (HeadCall.universal.{0}.mpr (HeadCall.universal.{u}.mp p) _ Q)

theorem gone (lo : Nat) :
    (¬ ∀ (I : Type u) (H : Spec I), EP H) ↔ LambdaInput.Gone Q lo := by
  constructor
  · intro bad
    obtain ⟨_, _, _, _, _, _, _, l⟩ := criterion.mp bad
    exact l.gone lo
  · intro h p
    exact LambdaInput.enough (.inr (.inl h))
      (HeadCall.universal.{0}.mpr (HeadCall.universal.{u}.mp p) _ Q)

section Controls
open OneEntry.Control (U V)

/-- Both sides diverge, neither annotation reduces to the other, even
    ordinary b is missing at X, and the contractum is nevertheless sorted. -/
theorem success :
    let X := wrap U
    let Y := wrap V
    R Q [] (source X Y) (sort a) ∧ WeakHead.Step (source X Y) (target X Y) ∧
    Diverges (source X Y) ∧ Diverges (target X Y) ∧
    (¬ Red X Y) ∧ (¬ Red Y X) ∧ (¬ D Q [] X (sort b)) ∧
    R Q [] (target X Y) (sort a) := by
  obtain ⟨x, y, c, l, r, _, d⟩ := Same.incomparable
  have t := step (wrap U) (wrap V)
  have p := forever (wrap U) (wrap V)
  have z : Answer (wrap U) :=
    ⟨_, .pi .refl Control.square.left.red, OneEntry.Identity.extend Control.answer.1⟩
  exact ⟨input x y c, t, p.before t, p, l, r, d, exactTarget x y c z⟩

/-- Without legal inputs genuine permanent loss of typability is easy.
    There is no sorted precursor of the indicated form in this example. -/
theorem excluded :
    Diverges (target (sort a) (sort b)) ∧ ¬ Recover Q [] (target (sort a) (sort b)) ∧
      ¬ CanType Q [] (source (sort a) (sort b)) := by
  refine ⟨forever _ _, fun h => noInput.2.2 (retained (loops.app _) h), ?_⟩
  rintro ⟨_, k⟩
  obtain ⟨_, _, f, i, _⟩ := Pair.appInv k
  obtain ⟨_, _, r, _, _⟩ := Repair.generation f
  obtain ⟨_, _, eq, p, _⟩ := r.pi_inv
  cases eq
  have c := (Uniqueness.piParts ((Conv.red (identityType i)).trans (.symm (.red p)))).2
  cases Uniqueness.sortEq (show Conv (sort a) (sort b) from c)

end Controls
end FrontierResearch.PersistentSorting.SingleStep
