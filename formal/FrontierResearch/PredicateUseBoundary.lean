import FrontierResearch.PredicateUsePacked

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

open PredicateBinder (packed)
open NormalLoss (Pinned)
open ActualIdentity (Crossing)

theorem noLink (r : Rules P e) (v : PairData P e p₀ I L) (l : Lost P [] L)
    (h : Head p₀ (lam A b)) : ¬ Link 0 (b.inst (before e)) (b.inst (after e)) :=
  fun g => TwoActual.noSort.mp l (body r v h g)

theorem unstable (v : Input P e (A :: Z) E σ) (a : Pinned P e Z A E σ)
    (l : Lost P [] (E.sub σ)) : ¬ GoodType e (Z.length+1) (sh A) := by
  intro h
  obtain ⟨_, _, d⟩ := PredicateBinder.comparison v a
  obtain ⟨_, q, b⟩ := coverPacked v a.formal h
  rw [q] at d
  exact TwoActual.noSort.mp l (covered v.rules d .nil b)

theorem noWalk (v : Crossing P e Y C X V) : ¬ Walk 0 X V := by
  intro h
  obtain ⟨_, j, y⟩ := h.move v.body
  cases j.red.fromSort
  exact v.under .refl _ y

theorem noMeet (v : Crossing P e Y C X V) : ¬ Meets 0 X X := by
  rintro ⟨_, h, _, n⟩
  obtain ⟨_, j, y⟩ := h.project v.step.one.red
  cases n.normal y
  obtain ⟨_, k, t⟩ := h.move v.body
  cases k.red.fromSort
  exact (ActualIdentity.loseLater (v.rest.choose_spec.first) v.under j.red) .refl _ t

theorem normalBody (r : Rules P e) (v : PairData P e p₀ I L) (n : NF p₀)
    (l : Lost P [] L) : 2 ≤ uses p₀ := by
  have t : ¬ uses p₀ ≤ 1 := fun g => TwoActual.noSort.mp l (oneUse r v n g)
  omega

end FrontierResearch.PredicateUse
