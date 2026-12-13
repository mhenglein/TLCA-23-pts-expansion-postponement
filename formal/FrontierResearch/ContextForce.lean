import FrontierResearch.ContextInput
import FrontierResearch.UniversalTest
import FrontierResearch.NeutralCase

namespace FrontierResearch.ContextForce
open Tm Regular ContextStep ContextInput HeadCall
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {A B b a m n U T W v : Tm S} {e p : S}

/-- Drop a declaration without exhibiting a term of its type. -/
theorem drop (g : Valid P .only Γ) (h : Recover P (W :: Γ) (sh m)) : Recover P Γ m := by
  obtain ⟨_, r, _, d⟩ := h
  have l := r.ren Nat.pred
  rw [Thin.lower] at l
  exact ⟨_, l, _, Thin.drop g d r⟩

private theorem fixed {i} (r : Red (var i) U) : U = var i :=
  r.preserve (Q := fun z => z = var i) (by rintro _ _ rfl h; cases h; rfl) rfl

theorem spine {i} (r : Red (app (var i) a) U) :
    ∃ v, U = app (var i) v ∧ Red a v := by
  obtain ⟨_, _, f, k, l⟩ := Root.fromApp r
  cases fixed f
  rcases l with eq | ⟨_, _, eq, _⟩
  · exact ⟨_, eq, k⟩
  · cases eq

theorem rigid {i} (r : Red (app (app (var i) m) n) U) :
    ∃ v w, U = app (app (var i) v) w ∧ Red m v ∧ Red n w := by
  obtain ⟨_, _, f, k, l⟩ := Root.fromApp r
  obtain ⟨_, rfl, j⟩ := spine f
  rcases l with eq | ⟨_, _, eq, _⟩
  · exact ⟨_, _, eq, j, k⟩
  · cases eq

/-- The extra binder forces the assigned type of the body to be sorted.
    Its subject and its type can both be instantiated at e. -/
theorem sortedBody (s : P.ax e e) (h : Recover P Γ (lam (sort e) (sh m))) :
    ∃ n U p, Red m n ∧ R P Γ n U ∧ R P Γ U (sort p) := by
  obtain ⟨_, r, _, g⟩ := h
  obtain ⟨_, _, rfl, x, y⟩ := Root.fromLam r
  cases x.fromSort
  obtain ⟨_, _, _, d, w⟩ := Repair.generation g
  obtain ⟨_, k⟩ := codomain w
  have z := (valid w).sorts s
  have q := y.sub (single (sort e))
  rw [← Tm.inst, inst_ren_succ] at q
  exact ⟨_, _, _, q, instantiate d z, instantiate k z⟩

private theorem latterInst (h b a : Tm S) :
    (tagged h b).inst a = app (app h a) (b.inst a) := by
  change app (app ((sh h).inst a) a) (b.inst a) = _
  rw [inst_ren_succ]

/-- Every assignment to g v is below h a b[a/z] if v is any reduct
    of a. Here g is newest, h is the preceding variable. -/
theorem result (r : Red (sh a) v)
    (d : R P (after A b :: Γ) (app (var 0) v) T) :
    Red (app (app (var 1) (sh a)) (sh (b.inst a))) T := by
  obtain ⟨_, _, f, _, t⟩ := Pair.appInv d
  have k : Red (sh (latter A (var 0) b)) _ := Pair.varInv f .zero
  rw [latterShift] at k
  obtain ⟨_, _, eq, _, c⟩ := k.pi_inv
  cases eq
  have q := (Root.arg _ r).trans ((c.sub (single v)).trans t)
  rw [latterInst, ← ren_inst] at q
  exact q

theorem fromTwo (g : Valid P .only Γ)
    (h : NeutralCase.Twice P (after A b :: Γ) (app (var 0) (sh a))) :
    Recover P Γ (b.inst a) := by
  obtain ⟨_, _, l, y, _, z⟩ := h
  obtain ⟨_, rfl, r⟩ := spine l
  obtain ⟨_, _, rfl, _, j⟩ := rigid (result r y)
  obtain ⟨_, _, _, k, _⟩ := Pair.appInv z
  exact drop g ⟨_, j, _, k⟩

theorem extract (s : P.ax e e) (g : Valid P .only Γ)
    (h : Recover P (after A b :: Γ) (subject e a)) : Recover P Γ (b.inst a) := by
  obtain ⟨_, _, _, l, y, z⟩ := sortedBody s h
  exact fromTwo g ⟨_, _, l, y, _, z⟩

/-- Introduce a fresh h of checker type. The two declarations and
    the original subject satisfy precisely the special test. -/
theorem encode (u : ContextInput.Rules P e) (d : R P (A :: Γ) b B)
    (w : R P Γ (pi A B) (sort p)) {L} (y : R P Γ a L) (r : Red A L) :
    let Δ := checker e A B :: Γ
    let G := before (sh A) (underOne b)
    let J := after (sh A) (underOne b)
    R P Δ G (sort e) ∧ R P Δ J (sort e) ∧
    CanType P (G :: Δ) (subject e (sh a)) := by
  obtain ⟨_, x⟩ := domain w
  have t := prepare u w
  have k : R P (checker e A B :: Γ) (var 0) (checker e (sh A) (underOne B)) := .start t
  have f : R P (checker e A B :: Γ) (lam (sh A) (underOne b)) (pi (sh A) (underOne B)) :=
    .wk (.abs d w) t
  obtain ⟨v, z⟩ := formations u (.wk x t) k f (below d t)
  exact ⟨v, z, _, input u k f v (.wk y t) (r.ren Nat.succ)⟩

theorem decode (u : ContextInput.Rules P e)
    (w : R P Γ (pi A B) (sort p))
    (h : Recover P (after (sh A) (underOne b) :: checker e A B :: Γ)
      (subject e (sh a))) : Recover P Γ (b.inst a) := by
  have k := extract u.ax ((valid w).extend (prepare u w)) h
  rw [← ren_inst] at k
  exact drop (valid w) k

theorem calls (u : ContextInput.Rules P e) (h : ContextStep.Test P e) : HeadCall.Test P := by
  intro Γ A b a T d
  obtain ⟨_, _, f, y, _⟩ := Pair.appInv d
  obtain ⟨_, _, r, x, w⟩ := Repair.generation f
  obtain ⟨_, _, eq, l, _⟩ := r.pi_inv
  cases eq
  obtain ⟨k, z, _, v⟩ := encode u x w y l
  exact decode u w (h k z v)

theorem rules : ContextInput.Rules Universal.Ω none := ⟨trivial, fun _ => trivial⟩

theorem omega : EP Universal.Ω ↔ ContextStep.Test Universal.Ω none :=
  ⟨fun ep => test _ (single (ContextStep.necessary ep)),
    fun h => HeadCall.fixed.mpr (calls rules h)⟩

theorem criterion : (∀ (S : Type u) (P : Spec S), EP P) ↔
    ContextStep.Test Universal.Ω none :=
  HeadCall.universal.trans (HeadCall.fixed.symm.trans omega)

theorem singleOmega : (∀ (S : Type u) (P : Spec S), EP P) ↔ Single Universal.Ω :=
  criterion.trans ⟨fun h => single (ContextStep.necessary (omega.mpr h)), test _⟩

theorem moveOmega : (∀ (S : Type u) (P : Spec S), EP P) ↔ Move Universal.Ω :=
  singleOmega.trans ⟨fun h => ContextStep.necessary (omega.mpr (test _ h)), single⟩

open Universal FiniteTable Guard

/-- Recover the test on Ω from its copy in the quantified universe. -/
theorem pull (h : Single UniversalTest.lifted.{u}) : HeadCall.Test Ω := by
  intro Γ A b a T d
  let f := @ULift.up.{u,0} Code
  let g := @ULift.down.{u,0} Code
  have u : ContextInput.Rules UniversalTest.lifted.{u} (f none) := ⟨trivial, fun _ => trivial⟩
  have l := translate (Q := UniversalTest.lifted.{u}) f (fun r => r) (fun r => r) d
  obtain ⟨_, r, _, y⟩ := calls u (test _ h) l
  have z := translate (Q := Ω) g (fun r => r) (fun r => r) y
  have k : Red ((changeSort f b).inst (changeSort f a)) _ := r
  rw [← instanceEq] at k
  have t := reduces g k
  have inv (x : Tm Code) := roundTrip (g := g) (f := f) x (fun _ _ => rfl)
  have e : changeSort g ∘ changeSort f = id := funext inv
  rw [List.map_map, e, List.map_id] at z
  rw [inv] at t
  exact ⟨_, t, _, z⟩

theorem singleCriterion : (∀ (S : Type u) (P : Spec S), EP P) ↔
    (∀ (S : Type u) (P : Spec S), Single P) :=
  ⟨fun h _ _ => single (ContextStep.necessary (h _ _)),
    fun h => HeadCall.universal.mpr (pull (h _ UniversalTest.lifted.{u}))⟩

theorem moveCriterion : (∀ (S : Type u) (P : Spec S), EP P) ↔
    (∀ (S : Type u) (P : Spec S), Move P) :=
  ⟨fun h _ _ => ContextStep.necessary (h _ _),
    fun h => singleCriterion.mpr (fun _ _ => single (h _ _))⟩

/-- The application already has an R type on both sides. The two
    assignments differ by one step. The original assignment is sorted
    in both contexts. Ask only for two successive typings of a reduct. -/
def ApplicationTest (P : Spec S) (e : S) :=
  ∀ {Γ A b a T U}, R P Γ (before A b) (sort e) → R P Γ (after A b) (sort e) →
    Erasing.One T U →
    R P (before A b :: Γ) (app (var 0) (sh a)) T →
    R P (before A b :: Γ) T (sort e) → R P (after A b :: Γ) T (sort e) →
    R P (after A b :: Γ) (app (var 0) (sh a)) U →
    NeutralCase.Twice P (after A b :: Γ) (app (var 0) (sh a))

theorem twoNecessary (ep : EP P) : ApplicationTest P e := by
  intro Γ A b a T U _ _ _ _ _ _ d
  obtain ⟨_, s⟩ := Pair.appSort d
  exact ⟨_, _, .refl, d, _, Repair.exactSort (Repair.drop (ep _ _ _ s))⟩

theorem assignmentStep (h A b a : Tm S) :
    Erasing.One (sh (app (app h a) (app (lam A b) a))) (sh (app (app h a) (b.inst a))) := by
  change Erasing.One (app (sh (app h a)) (app (lam (sh A) (underOne b)) (sh a)))
    (app (sh (app h a)) ((b.inst a).ren Nat.succ))
  rw [ren_inst]
  exact .arg .beta

theorem twoCalls (u : ContextInput.Rules P e) (t : ApplicationTest P e) : HeadCall.Test P := by
  intro Γ A b a T d
  obtain ⟨_, _, f, y, _⟩ := Pair.appInv d
  obtain ⟨B, _, r, x, w⟩ := Repair.generation f
  obtain ⟨_, _, eq, l, _⟩ := r.pi_inv
  cases eq
  obtain ⟨i, j, _⟩ := encode u x w y l
  have k := prepare u w
  have h : R P (checker e A B :: Γ) (var 0) (checker e (sh A) (underOne B)) := .start k
  have g : R P (checker e A B :: Γ) (lam (sh A) (underOne b)) (pi (sh A) (underOne B)) :=
    .wk (.abs x w) k
  obtain ⟨old, z⟩ := useBefore h g i (.wk y k) (l.ren Nat.succ)
  have now := useAfter (h := var 0) (b := underOne b) j (.wk y k) (l.ren Nat.succ)
  have both := t (a := sh a) i j (assignmentStep _ _ _ _) old (.wk z i) (.wk z j) now
  have out := fromTwo ((valid k).extend k) both
  rw [← ren_inst] at out
  exact drop (valid k) out

theorem twoCriterion : (∀ (S : Type u) (P : Spec S), EP P) ↔ ApplicationTest Ω none :=
  HeadCall.universal.trans
    ⟨fun t => twoNecessary (HeadCall.fixed.mpr t), fun h => twoCalls rules h⟩

/-- If the reduction can be undone by further reduction, even the
    original assigned type survives in R. -/
theorem backStep (x : R P Γ U (sort p)) (r : Red U W) (d : R P (W :: Γ) m T) :
    R P (U :: Γ) m T := by
  have z : MapTo P .only (W :: Γ) (U :: Γ) var := by
    refine ⟨(valid x).extend x, ?_⟩
    intro i D l
    rw [sub_id]
    cases l with
    | zero => exact .reduce rfl (.start x) (r.ren _)
    | succ j => exact .wk ((valid x).vars j) x
  have k := transport d z
  rwa [sub_id, sub_id] at k

/-- The step must be strict. Ordinary typing still holds at exactly
    the original type. All reducts of the same subject would lack R types. -/
theorem failure (bad : ¬ EP P) :
    ∃ Γ A b a T, R Ω Γ (before A b) (sort none) ∧ R Ω Γ (after A b) (sort none) ∧
    Erasing.One (before A b) (after A b) ∧ (¬ Red (after A b) (before A b)) ∧
    R Ω (before A b :: Γ) (subject none a) T ∧ D Ω (after A b :: Γ) (subject none a) T ∧
    ¬ Recover Ω (after A b :: Γ) (subject none a) := by
  apply Classical.byContradiction
  intro no
  apply bad
  suffices t : ContextStep.Test Ω none from criterion.mpr t S P
  intro Γ A b a T w x d
  apply Classical.byContradiction
  intro miss
  have k := one A b
  exact no ⟨_, _, _, _, _, w, x, k, fun r => miss ⟨_, .refl, _, backStep x r d⟩,
    d, Subject.narrow (.cons .same k.red x) (Subject.sound d), miss⟩

end FrontierResearch.ContextForce
