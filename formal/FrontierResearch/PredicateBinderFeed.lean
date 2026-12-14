import FrontierResearch.PredicateBinderNormal

namespace FrontierResearch.PredicateBinder
open Tm Regular
open ContextStep (sh)
open NormalTelescope (feed dummy abs tail closeProd)
open TwoActual (Input)
open TwinStream (Head)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e q t : S} {A T E f g d m : Tm S}
  {σ τ : Nat → Tm S} {i j l : Nat} {h : Tm S}

def extend (Z : List (Tm S)) (σ : Nat → Tm S) (g : Tm S) (i : Nat) :=
  if i < Z.length then σ i else Tm.single g (i-Z.length)

theorem feedHead (Z : List (Tm S)) (σ : Nat → Tm S) (g m : Tm S) :
    Head (feed Z σ ((abs Z m).inst g)) (m.sub (extend Z σ g)) := by
  have j : NormalTelescope.skip Z (extend Z σ g) = Tm.single g := by
    funext i
    simp [NormalTelescope.skip, extend, Nat.not_lt.mpr (Nat.le_add_left Z.length i)]
  have h := NormalTelescope.headFeed Z (extend Z σ g) m
  rw [j] at h
  rw [TwoActual.feedEq (Z := Z) (τ := extend Z σ g) (by intro i l; simp [extend, l])]
  exact h

def output (e : S) (g A E : Tm S) (σ : Nat → Tm S) :=
  applyTo g (A.sub (tail σ)) (family e (A.sub (tail σ)) (E.sub (lift (tail σ)))) (σ 0)

theorem innerSub (v : Input P e (A :: Z) E σ) (g : Tm S) :
    (inner e Z A E).sub (extend (A :: Z) σ g) = output e g A E σ := by
  have t : tail (extend (A :: Z) σ g) = extend Z (tail σ) g := by
    funext i
    simp [extend, NormalTelescope.tail]
  have q := NormalTelescope.scope (NormalLoss.inputPrefix v).typed (extend Z (tail σ) g)
    (tail σ) (by intro i l; simp [extend, l])
  rw [sub, sub] at q
  have j (T : Tm S) : (sh T).sub (extend (A :: Z) σ g) = T.sub (extend Z (tail σ) g) := by
    rw [sh, sub_ren, ← t]
    rfl
  rw [inner, applySub, j, j]
  simp only [family, dummy, output, sub, NormalTelescope.arrSub, (Tm.pi.inj q).1,
    (Tm.pi.inj q).2]
  simp [extend, Tm.single]

theorem run (v : Input P e (A :: Z) E σ) (g : Tm S) :
    Head (app (runner e (A :: Z) σ) ((bundled e Z A E).inst g)) (output e g A E σ) := by
  refine .cons .root ?_
  rw [ClosedReturn.runInst, ← innerSub v]
  exact feedHead _ _ _ _

theorem packedHead (v : Input P e (A :: Z) E σ) :
    Head (app (packed e Z A E σ) (after e)) (dummy e (E.sub σ)) := by
  have d := closeProd v.rules v.tel (v.tel.valid.sorts v.rules.ax)
  have f := (ClosedReturn.runTyped v.rules v.tel v.args).1
  have h := ((expose d f (after e) (bundled e Z A E)).trans
    (immediate _ _ _ _)).trans (run v _)
  rw [← NormalTelescope.finish E σ]
  exact h.trans ((immediate _ _ _ _).trans (headDummy _ _ _ _))

end FrontierResearch.PredicateBinder
