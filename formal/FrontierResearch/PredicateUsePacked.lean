import FrontierResearch.PredicateUseScope

namespace FrontierResearch.PredicateUse
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh underOne)
open NormalTelescope (Rules Tel Supply prod feed dummy wrap closedRen closed anywhere check system)
open NormalReturn (arr arrRen)
open SingleChange (SomeSort)
open TwoActual (Input)
open ClosedReturn (H identity Lost)
open SingleChange (Change Trial tag packClosed arrow longer concat)
open HeadCall (CanType Recover)
open ActualIdentity (ident)
open TwinStream (Head)
open NormalTelescope (applyConv dummySort)
open MarkedStop (Hide)
open Delay (advance)
open FixedPredicate (Track still varStill variableAt openLam present)
open NormalTelescope (abs tail closeAbs closeProd)
open TwoActual (Six)
open PredicateBinder (PairData Failure before after base testTy delay predTy normal use applyTo)
open PrefixCalls (Walk)
open DelayedTree (Stable Fixed)
open NormalTelescope (scope)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p q s t o : S}
  {A B C L X Y T U V W I E F G M N f g b c a d m n z : Tm S}
  {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat} {i j k l lo : Nat}
  {R₀ D₀ p₀ r z₀ H₀ J K O y h u w : Tm S}

open PredicateBinder (family familyTy inner packed bundled runner packedTy)

theorem shifted (r : Rules P e) (x : R P Z A (sort e)) (c : R P (A :: Z) E (sort e)) :
    count (Z.length + 1) (sh A) = 0 ∧ count (Z.length + 1) (sh (family e A E)) = 0 := by
  have f := familyTy r x c
  exact ⟨outside (Has.wk x x) (Nat.le_refl _), outside (Has.wk f x) (Nat.le_refl _)⟩

theorem innerCount (r : Rules P e) (x : R P Z A (sort e)) (c : R P (A :: Z) E (sort e)) :
    count (A :: Z).length (inner e Z A E) = 1 := by
  obtain ⟨u, v⟩ := shifted r x c
  simp [inner, applyTo, count, u, v]

theorem packedCount (v : Input P e (A :: Z) E σ) (x : R P Z A (sort e)) :
    uses (packed e Z A E σ) = 2 := by
  have d := closeProd v.rules v.tel (v.tel.valid.sorts v.rules.ax)
  have f := (ClosedReturn.runTyped v.rules v.tel v.args).1
  rw [packed, countPredicate, closedCount d, runner, closedCount f, bundled, countAbs v.tel,
    innerCount v.rules x v.typed]

theorem coverAbs (z : Tel P Z) (h : Covered e Z.length m) : Covered e 0 (abs Z m) := by
  induction z generalizing m with
  | nil => exact h
  | cons _ _ x j => exact j (.lam (absent (outside x (Nat.le_refl _)) _) h)

theorem coverPacked (v : Input P e (A :: Z) E σ) (x : R P Z A (sort e))
    (h : GoodType e (Z.length+1) (sh A)) :
    ∃ b, packed e Z A E σ = lam (base e) b ∧ Covered e 0 b := by
  have d := closeProd v.rules v.tel (v.tel.valid.sorts v.rules.ax)
  have f := (ClosedReturn.runTyped v.rules v.tel v.args).1
  have a : Covered e (A :: Z).length (inner e Z A E) :=
    .app (.app (.enter h) (absent (shifted v.rules x v.typed).2 _)) (.var (Nat.zero_ne_add_one _))
  exact ⟨_, rfl, .app (.app (.enter (GoodType.closed e d (v.tel.normalProd .sort)))
    (absent (closedCount f) _)) (coverAbs v.tel a)⟩

end FrontierResearch.PredicateUse
