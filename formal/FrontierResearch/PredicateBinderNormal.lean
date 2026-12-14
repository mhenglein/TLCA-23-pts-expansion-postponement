import FrontierResearch.PredicateBinderDirect

namespace FrontierResearch.PredicateBinder
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalTelescope (Rules Tel prod abs closeProd)
open TwoActual (Input)
open SingleChange (longer concat)
universe u
variable {S : Type u} {P : Spec S} {Δ Z : List (Tm S)} {e q t : S}
  {A T E F f g b a d m n z : Tm S} {σ : Nat → Tm S} {i j l : Nat} {r y h u w : Tm S}

theorem applyNormal (x : NF A) (y : NF F) (z : NF a) (i : Nat) :
    NF (applyTo (var i) A F a) :=
  .app (.app (.app .var x (by intro _ _ h; cases h)) y (by intro _ _ h; cases h)) z
    (by intro _ _ h; cases h)

theorem abstractOver (r : Rules P e) (z : Tel P Z) (v : Valid P .only Δ)
    (d : R P (Z ++ Δ) m T) (g : R P (Z ++ Δ) T (sort e)) :
    R P Δ (abs Z m) (prod Z T) := by
  induction z generalizing m T with
  | nil => exact d
  | cons z _ x j =>
    have t := Has.prod (longer (concat z.valid v) x) g (r.rule _)
    exact j (.abs d t) t

def inner (e : S) (Z : List (Tm S)) (A E : Tm S) :=
  applyTo (var (Z.length + 1)) (sh A) (sh (family e A E)) (var 0)

theorem innerTy (v : Input P e (A :: Z) E σ) (a : R P Z A (sort e)) :
    R P ((A :: Z) ++ [base e]) (inner e Z A E) (sort e) ∧ NF (inner e Z A E) := by
  have b := baseSort v.rules
  have w := Tel.nil.valid.extend b
  have d := concat v.tel.valid w
  have l := SingleChange.beforeVars b (SingleChange.firstVar b []) (A :: Z)
  have u := use (d.vars l) (longer d (Has.wk a a))
    (longer d (Has.wk (familyTy v.rules a v.typed) a)) (longer d (Has.start a))
    (.red .refl)
  cases v.tel with
  | cons _ n _ =>
    have q : NF (family e A E) := .lam n (.pi .sort (v.normal.ren _))
    exact ⟨u, applyNormal (n.ren _) (q.ren _) .var _⟩

def bundled (e : S) (Z : List (Tm S)) (A E : Tm S) :=
  abs (A :: Z) (inner e Z A E)

def runner (e : S) (Z : List (Tm S)) (σ : Nat → Tm S) :=
  lam (prod Z (sort e)) (ClosedReturn.run Z σ)

def packed (e : S) (Z : List (Tm S)) (A E : Tm S) (σ : Nat → Tm S) :=
  predicate e (prod (A :: Z) (sort e)) (runner e (A :: Z) σ) (bundled e Z A E)

theorem packedTy (v : Input P e (A :: Z) E σ) (a : R P Z A (sort e)) :
    R P [] (packed e Z A E σ) (testTy e) ∧ NF (packed e Z A E σ) := by
  obtain ⟨d, n⟩ := innerTy v a
  have r := v.rules
  have b := abstractOver r v.tel (Tel.nil.valid.extend (baseSort r)) d ((valid d).sorts r.ax)
  have u := closeProd r v.tel (v.tel.valid.sorts r.ax)
  obtain ⟨f, y⟩ := ClosedReturn.runTyped r v.tel v.args
  exact ⟨form r u f b (.red .refl),
    .lam (normal e).1 (applyNormal (v.tel.normalProd .sort) y (v.tel.normalAbs n) _)⟩

end FrontierResearch.PredicateBinder
