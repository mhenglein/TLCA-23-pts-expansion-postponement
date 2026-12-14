import SoleRedexIdentity
import ShortContextPack

namespace FrontierResearch.SoleRedex.Sorted
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open NormalTelescope (Rules closedRen prod)
open ContextStep (sh)
open ShortContext.Pack (bundle use pick normalUse ask normalAsk)
open ClosedReturn (identity)
open HeadCall (CanType)
open Fixed (finish initialDomain spine args scope checkBody code)
universe u
variable {S : Type u} {P : Spec S} {e p : S} {Γ Z : List (Tm S)}
  {W T U B A G X Y m J E : Tm S} {σ : Nat → Tm S}

def accept (e : S) (W T : Tm S) := pi W (pi T (sort e))
def decl (e : S) (W T : Tm S) := bundle e W (accept e W T) (sort e)
def argsAt (e : S) : Nat → Tm S
  | 0 => use e 2
  | i + 1 => args e (i + 1)
def inside (e : S) := app (app (var 0) (identity e)) (sh (use e 2))
def check (e : S) := app (use e 1) (use e 2)
def term (e : S) (X : Tm S) := app (check e) (lam X (inside e))

/-- Wrap a lambda in a checker without adding a second free variable
    or a second redex. T is the sorted type, under g:W, of that lambda. -/
theorem wellFormed (r : Rules P e) (w : R P [] W (sort e)) (t : R P [W] T (sort e)) :
    R P [] (accept e W T) (sort e) ∧ R P [] (decl e W T) (sort e) := by
  have c := Has.prod w (Has.prod t (((valid t).extend t).sorts r.ax) (r.rule _)) (r.rule _)
  exact ⟨c, ShortContext.Pack.package r.toRules w c (.ax r.ax)⟩

theorem acceptAt (r : Rules P e) (w : R P [] W (sort e)) (t : R P [W] T (sort e))
    (x : R P [] X (sort e)) (k : R P [W] (lam X (spine e)) U) (j : Conv U T) :
    R P [decl e W T] (term e X) (sort e) := by
  obtain ⟨c, g⟩ := wellFormed r w t
  have a := Has.reduce rfl (ShortContext.Pack.applyBundle r.toRules g (i := 2) (by decide))
    (ShortContext.Pack.first _ _ _ _).red
  have b := Has.reduce rfl (ShortContext.Pack.applyBundle r.toRules g (i := 1) (by decide))
    (ShortContext.Pack.second _ _ _ _).red
  rw [sh, closedRen w] at a
  rw [sh, closedRen c] at b
  have l : MapTo P .only [W] [decl e W T] (Tm.single (use e 2)) := by
    refine ⟨valid a, ?_⟩
    intro _ _ h
    cases h with
    | zero => rw [← inst, inst_ren_succ]; exact a
    | succ j => cases j
  have v := transport k l
  rw [sub, NormalTelescope.closed x] at v
  have u := Has.app (B := pi T (sort e)) b a
  exact NormalTelescope.applyConv (B := sort e) u v (convSub j _)

theorem checkNF (e : S) : NF (check e) :=
  .app (normalUse e 1) (normalUse e 2) (by intro _ _ h; cases h)

theorem insideNF (r : Rules P e) : NF (inside e) :=
  .app (.app .var (ClosedReturn.fixed r).2.1 (by intro _ _ h; cases h))
    ((normalUse e 2).ren _) (by intro _ _ h; cases h)

theorem normal (r : Rules P e) (n : NF Y) : NF (term e Y) :=
  .app (checkNF e) (.lam n (insideNF r)) (by intro _ _ h; cases h)

theorem erase (r : Rules P e) (z : Erase X Y) : Erase (term e X) (term e Y) :=
  .arg (checkNF e) (by intro _ _ h; cases h) (.ann z (insideNF r))

/-- Any assignment to (p L) e is below the first head return of W.
    The application to L selects W even if the other branches change. -/
theorem restore (r : Rules P e) (w : R P [] W (sort e)) (ex : Red W (NormalTelescope.dummy e J))
    (a : R P [decl e W T] (ask e) m) (k : R P [decl e W T] m (sort p)) :
    CanType P [W] (SortArgument.five e) := by
  obtain ⟨X, Y, h⟩ := HeadFrame.readyOf (WeakHead.standard ex)
  obtain ⟨_, _, eq, l, _⟩ := (h.factor ex).pi_inv
  cases eq
  have f := (ShortContext.Pack.first e (sh W) (sh (accept e W T)) (sort e)).trans
    (h.ren Nat.succ)
  have b := ShortContext.Pack.bound a f (fun y => ShortContext.Pack.readBundle y)
  have i : Red (sh (Y.inst (sort e))) m := by rw [sh, ren_inst]; exact b
  obtain ⟨_, d, u⟩ := NormalTelescope.strip (valid w) i k
  have j := SortArgument.applyAtSort r.toRules w (h.red.trans (.pi l .refl))
  have v := Has.reduce rfl j (d.ren Nat.succ)
  have g := (valid v).sorts r.ax
  exact ⟨_, .abs (.wk v g) (NormalTelescope.dummySort r (.wk u w))⟩

theorem project (r : Rules P e) (v : Fixed.Input P e B W)
    (ex : Red W (NormalTelescope.dummy e J))
    (h : CanType P [decl e W T] (term e (finish e B))) :
    CanType P [W] (SortArgument.five e) := by
  obtain ⟨_, u⟩ := h
  obtain ⟨_, _, _, d, _⟩ := Pair.appInv u
  have t := read (Z := scope e B) (E := checkBody e B) (σ := argsAt e)
    (v.step r).right (valid u) ⟨_, d⟩
  rw [checkBody, ActualIdentity.tagSub] at t
  obtain ⟨_, _, a, b⟩ := SingleChange.newTag r (valid u) (normalAsk e) t
  exact restore r v.domain ex a b


/-- A check at one sort in a one-variable context. The target
    assignment is unconstrained. -/
def Test (P : Spec S) (e : S) :=
  ∀ ⦃G M N⦄, R P [] G (sort e) → R P [G] M (sort e) → Erase M N → NF N →
    CanType P [G] N

theorem necessary (ep : EP P) : Test P e := by
  intro G M N _ u k _
  exact ⟨_, Repair.exactSort (Repair.drop (ep _ _ _
    (Subject.reduction (Subject.sound u) k.one.red)))⟩

/-- The data of a miss in the fixed family. All the redex information
    concerns the subject. G itself need not have a normal form. -/
structure Miss (P : Spec S) (e : S) (B W T : Tm S) : Prop where
  input : Fixed.Input P e B W
  expanded : R P [W] (lam (initialDomain e B) (spine e)) T
  assignment : R P [W] T (sort e)
  context : R P [] (decl e W T) (sort e)
  source : R P [decl e W T] (term e (initialDomain e B)) (sort e)
  drop : Erase (term e (initialDomain e B)) (term e (finish e B))
  normal : NF (term e (finish e B))
  ordinary : D P [decl e W T] (term e (finish e B)) (sort e)
  lost : ¬ CanType P [decl e W T] (term e (finish e B))

def Failure (P : Spec S) (e : S) :=
  ∃ Z E σ W J T, Fixed.Request P e Z E σ W J ∧ Miss P e (code e Z E σ) W T

theorem failure (r : Rules P e) (h : ¬ Fixed.Five P e) : Failure P e := by
  apply Classical.byContradiction
  intro no
  apply h
  intro Z E σ W J d
  have v := d.input r
  obtain ⟨T, k, t⟩ := v.idSource r
  have a := acceptAt r v.domain t (v.idStart r) k (.red .refl)
  have l := erase r (v.erase r)
  have n := normal r (v.step r).normal
  have u := Subject.reduction (Subject.sound a) l.one.red
  apply project (T := T) r v d.expose
  exact Classical.byContradiction fun bad => no
    ⟨_, _, _, _, _, _, d, v, k, t, (wellFormed r d.domain t).2, a, l, n, u, bad⟩

theorem Failure.excludes (h : Failure P e) : ¬ Test P e := by
  obtain ⟨_, _, _, _, _, _, _, v⟩ := h
  exact fun k => v.lost (k v.context v.source v.drop v.normal)

theorem Failure.refutes (h : Failure P e) : ¬ EP P :=
  fun ep => h.excludes (necessary ep)

theorem Miss.result (w : Miss P e B W T) :
    let X := term e (initialDomain e B)
    let Y := term e (finish e B)
    let G := decl e W T
    dev X = Y ∧ (∀ n, Erasing.One X n ↔ n = Y) ∧
    (∀ n, Red X n ↔ n = X ∨ n = Y) ∧ ¬ Final P [G] Y (sort e) := by
  refine ⟨w.drop.complete w.normal, fun n => ⟨w.drop.unique, ?_⟩, fun n =>
    ⟨w.drop.only w.normal, ?_⟩, fun f => w.lost ⟨_, Repair.exactSort (Repair.drop f)⟩⟩
  · rintro rfl; exact w.drop.one
  · rintro (rfl | rfl)
    · exact .refl
    · exact w.drop.one.red

open NormalTelescope (system rules starRules)

theorem universal : (∀ (I : Type u) (Q : Spec I), EP Q) ↔ Test system none :=
  ⟨fun h => necessary (NormalTelescope.systemEP h), fun h => Fixed.universalFive.mpr
    (Classical.byContradiction fun k => (failure rules k).excludes h)⟩

theorem single : EP Delay.P ↔ Test Delay.P () :=
  ⟨necessary, fun h => Fixed.singleFive.mpr
    (Classical.byContradiction fun k => (failure starRules k).excludes h)⟩

theorem universalFailure :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Failure system none :=
  ⟨fun h => failure rules (fun k => h (Fixed.universalFive.mpr k)),
    fun x h => x.refutes (NormalTelescope.systemEP h)⟩

theorem singleFailure : (¬ EP Delay.P) ↔ Failure Delay.P () :=
  ⟨fun h => failure starRules (fun k => h (Fixed.singleFive.mpr k)), Failure.refutes⟩

end FrontierResearch.SoleRedex.Sorted
