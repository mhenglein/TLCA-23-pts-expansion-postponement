import FrontierResearch.FixedPredicateSpine

namespace FrontierResearch.FixedPredicate
open Tm Regular
open NormalTelescope (Rules Tel dummy wrap anywhere dummySort)
open SingleChange (SomeSort)
open HeadCall (Recover)
open ActualIdentity (ident)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e q s t : S}
  {A C Y f g b a d m z : Tm S} {i j l : Nat}

def inner (e : S) (Y f : Tm S) := lam Y (wrap e (finish e f))
def result (e : S) (A Y C : Tm S) := pi Y (dummy e (mask A C))

theorem maskRed (v : Frame P e A Y C) : Red (mask A C) C := by
  have j : Red (app (ident A) (var 0)) (var 0) := .beta
  have l := Root.arg C j
  obtain ⟨_, u⟩ := v.body
  have q := NormalTelescope.scope u (single (var 0)) var (by
    intro i h
    cases i with
    | zero => rfl
    | succ i => simp at h)
  rw [inst, inst, q, sub_id] at l
  exact l

theorem drop (r : Rules P e) (v : Frame P e A Y C) (h : SomeSort P (Y :: Δ) C) :
    SomeSort P [Y] C := by
  obtain ⟨_, d⟩ := v.masked r Tel.nil.valid
  obtain ⟨_, _, l, t⟩ := h
  have g : Red (dummy e (mask A C)) (dummy e C) := .pi .refl ((maskRed v).ren _)
  exact SingleChange.stripDummy (valid d) (SingleChange.dropOlder (Γ := [Y]) (Δ := Δ)
    r (dummySort r d) g ⟨_, _, .pi .refl (l.ren _), dummySort r t⟩)

theorem resultTy (r : Rules P e) (v : Frame P e A Y C) :
    R P [] (result e A Y C) (sort e) := by
  obtain ⟨_, d⟩ := v.masked r Tel.nil.valid
  exact .prod v.right (dummySort r d) (r.rule _)

theorem build (r : Rules P e) (v : Frame P e A Y C)
    (d : R P (Y :: Δ) f (exposed e A C)) :
    R P Δ (inner e Y f) (result e A Y C) := by
  have z := (valid d).vars (SingleChange.firstVar v.right Δ)
  have u := send d z v.compatible.symm
  have j : Red (app (family e A C) (app (ident A) (var 0))) (dummy e (mask A C)) := by
    have q := Red.beta (A := A) (b := dummy e C) (a := app (ident A) (var 0))
    rw [inst, dummy, NormalTelescope.arrSub] at q
    exact q
  have t := Has.app (Has.reduce rfl u j) ((valid d).sorts r.ax)
  rw [inst_ren_succ] at t
  obtain ⟨_, a⟩ := ProductHead.previous ((valid d).vars .zero)
  obtain ⟨_, b⟩ := v.masked r (valid a)
  exact .abs (.abs (.wk t ((valid d).sorts r.ax)) (dummySort r b))
    (anywhere (resultTy r v) (valid a))

theorem openLam (w : R P Γ A (sort s)) (h : Recover P Γ (lam A m)) :
    Recover P (A :: Γ) m := by
  obtain ⟨_, l, _, y⟩ := h
  obtain ⟨_, _, rfl, r, u⟩ := Root.fromLam l
  obtain ⟨_, _, _, x, _⟩ := Repair.generation y
  exact ⟨_, u, _, ContextForce.backStep w r x⟩

theorem read (r : Rules P e) (v : Frame P e A Y C) (g : Valid P .only Δ)
    (h : Recover P Δ (inner e Y f)) (u : Track P (Y :: Δ) f (sectionTy e A C)) (b : still f) :
    SomeSort P [Y] C := by
  obtain ⟨_, _, _, l, x, y⟩ := ContextForce.sortedBody r.ax (openLam (anywhere v.right g) h)
  exact drop r v ⟨_, _, trackEnd r v u b l x, y⟩

end FrontierResearch.FixedPredicate
