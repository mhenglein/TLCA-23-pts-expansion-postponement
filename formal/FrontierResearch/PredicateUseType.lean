import FrontierResearch.PredicateUse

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

open DelayedTree (Admits)

theorem literal (e : S) : Stable (some k) (sort e) :=
  Fixed.stable ⟨fun _ => rfl, fun l => l.fromSort⟩ _

theorem atType (e : S) (h : Stable (some k) X) :
    Link k (app (before e) X) (app (after e) X) := by
  have a : Stable (some (k+1)) (sh X) := h.ren (Admits.shift _)
  have b : Stable (some (k+2)) (sh (sh X)) := a.ren (Admits.shift _)
  have j : Walk (k+2) (delay (sh (sh X)) (var 0)) (var 0) :=
    Walk.contract .nil b (var 0) (var 0)
  refine ⟨_, (Walk.contract .nil (literal e) _ X).trans ?_, Red.beta⟩
  apply Walk.lam .nil
  apply Walk.lam .nil
  exact Walk.app .nil j

def Meets (k : Nat) (A Y : Tm S) :=
  ∃ X, Walk k A X ∧ Red Y X ∧ Stable (some k) X

theorem applyType (e : S) (h : Meets k A Y) :
    Link k (app (before e) A) (app (after e) Y) := by
  obtain ⟨_, w, r, z⟩ := h
  obtain ⟨_, p, q⟩ := atType e z
  exact ⟨_, (Walk.app .nil w).trans p, (Red.app .refl r).trans q⟩

theorem noReduction (n : NF A) : Meets 0 A A :=
  ⟨_, .nil, .refl, Stable.top (fun r => n.frozen r)⟩

theorem fixed (x : R P [] X T) (n : NF X) : Meets k X X :=
  ⟨_, .nil, .refl, Fixed.stable ⟨closed x, fun r => n.frozen r⟩ _⟩

end FrontierResearch.PredicateUse
