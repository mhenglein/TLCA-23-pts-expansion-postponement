import FrontierResearch.HeadFrame
import FrontierResearch.Certify

namespace FrontierResearch.CastHead
open Tm Regular TwinStream HeadFrame
open Loop (Term s arr)
open Delay (P)
variable {X B t T e : Term} {Γ : List Term}

/-- X is the proposed next annotation. In the test e transports
    predicates from ★ → B to X. -/
def eqTy (X B : Term) :=
  pi (arr s s) (arr (app (var 0) ((arr s B).ren Nat.succ)) (app (var 0) (X.ren Nat.succ)))

def motive (X : Term) := lam s (arr (arr (X.ren Nat.succ) (var 0)) s)

def K (X B u : Term) :=
  pi (arr (arr X B) s)
    (app (var 0) (lam (X.ren Nat.succ) (app (app ((u.ren Nat.succ).ren Nat.succ) (var 0)) s)))

def cont (outer : Bool) (X B : Term) :=
  let k := K (X.ren Nat.succ) (B.ren Nat.succ) (var 0)
  lam (arr X (arr s B)) (if outer then arr s k else k)

def build (outer : Bool) (X B e : Term) :=
  app (app (app e (motive X)) (cont outer X B)) (lam X (var 0))

def ctx := [eqTy (var 1) (var 0), s, s]

/-- Both outputs really have reduction-only typings in X,B,e. -/
theorem generic (outer : Bool) :
    R P ctx (build outer (var 2) (var 1) (var 0)) s := by
  have t : R P [] s s := .ax trivial
  have g : R P [s,s] (eqTy (var 1) (var 0)) s := by
    apply Certify.sound (k := 14) (valid (Has.start (.wk t t)))
    rfl
  apply Certify.sound (k := 26) (valid (Has.start g))
  cases outer <;> rfl

/-- Returning the actual continuation (before supplying the identity)
    forces the missing conversion, even if its body is replaced by t. -/
theorem returns (d : D P Γ e (arr (arr X X) s)) (p : Red e (lam (arr X (arr s B)) t)) :
    Conv X (arr s B) := by
  cases Uniqueness.view (Subject.reduction d p) with
  | abs _ _ c =>
    have h := (Uniqueness.piParts (Uniqueness.piParts c).1).2
    have k := convSub h (single X)
    rw [← inst, inst_ren_succ, ← inst, inst_ren_succ] at k
    exact k.symm

def small := arr s s
def reflE := lam (arr s s) (lam (app (var 0) small) (var 0))
def first := build true small s reflE

theorem positive :
    R P [] reflE (eqTy small s) ∧ R P [] first s ∧
    Head first (frame () s (arr (arr small s) s) small small) := by
  refine ⟨?_, Certify.certificate (k := 26) rfl, ?_⟩
  · apply Certify.sound (k := 12) ⟨fun h => .ax h, fun h => by cases h⟩
    rfl
  · exact .cons (.left (.left .root)) (.cons (.left .root) (.cons .root .nil))

/-- A product cannot continue with the desired head steps just
    because its codomain has the right reduct. -/
def M := arr s (var 0)
def G := lam s (K M (var 0) (lam M (var 0)))
def addLayer (i : Nat) := app G (var i)
def goal := frame () s (arr (arr (M.ren Nat.succ) (var 1)) s)
  ((M.ren Nat.succ).ren Nat.succ) (((M.ren Nat.succ).ren Nat.succ).ren Nat.succ)

theorem belowBinder :
    R P [s] M s ∧ R P [s] (M.sub addLayer) s ∧ Layer addLayer ∧ M.sub addLayer ≠ M ∧
    Red (M.sub addLayer) goal ∧ R P [s] goal s ∧ ¬ Head (M.sub addLayer) goal := by
  have v := valid (Has.start (P := P) (k := .only) (Has.ax (s := ()) (t := ()) trivial))
  have m : R P [s] M s := Certify.sound (k := 6) v rfl
  have n : R P [s] (M.sub addLayer) s := Certify.sound (k := 24) v rfl
  have l : Layer addLayer := fun _ => .inr ⟨G,rfl⟩
  have c : M.sub addLayer ≠ M := by intro e; cases e
  have t : R P [s] goal s := Certify.sound (k := 22) v rfl
  refine ⟨m,n,l,c,?_, t, ?_⟩
  · exact .pi .refl .beta
  · exact fun h => noOpenStep l c h (Subject.sound t)

/-- With the identity as the visited lambda, the whole open head
    equation really can hold. The variable h is never applied. -/
def plain := arr s (Loop.frame (var 0))
def pureLayer (i : Nat) := app (lam s plain) (var i)

theorem noCall :
    Layer pureLayer ∧ (var 0).sub pureLayer ≠ var 0 ∧
    Head ((var 0).sub pureLayer) plain ∧ R P [s] plain s := by
  refine ⟨fun _ => .inr ⟨_,rfl⟩, (by intro h; cases h), .cons .root .nil, ?_⟩
  apply Certify.sound (k := 18) (valid (Has.start (Has.ax (s := ()) (t := ()) trivial)))
  rfl

end FrontierResearch.CastHead
