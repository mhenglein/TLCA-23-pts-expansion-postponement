import FrontierResearch.PredicateUseCover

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

/-- Count free occurrences at one index, including annotations. -/
def count (k : Nat) : Tm S → Nat
  | var i => if i = k then 1 else 0
  | sort _ => 0
  | app f a => count k f + count k a
  | lam X b | pi X b => count k X + count (k+1) b

theorem absent (v : count k m = 0) (e : S) : Covered e k m := by
  induction m generalizing k with
  | var => exact .var (by simpa [count] using v)
  | sort => exact .sort
  | app _ _ i j =>
    rw [count, Nat.add_eq_zero_iff] at v
    exact .app (i v.1) (j v.2)
  | lam _ _ i j =>
    rw [count, Nat.add_eq_zero_iff] at v
    exact .lam (i v.1) (j v.2)
  | pi _ _ i j =>
    rw [count, Nat.add_eq_zero_iff] at v
    exact .pi (i v.1) (j v.2)

theorem agreeExcept (v : count k m = 0) (d : ∀ i, i ≠ k → σ i = τ i) :
    m.sub σ = m.sub τ := by
  have up {k} {σ τ : Nat → Tm S} (p : ∀ i, i ≠ k → σ i = τ i) :
      ∀ i, i ≠ k+1 → lift σ i = lift τ i := by
    rintro (_|i) h
    · rfl
    rw [lift, lift, p i (by omega)]
  induction m generalizing k σ τ with
  | var i => exact d i (by simpa [count] using v)
  | sort => rfl
  | app _ _ i j =>
    rw [count, Nat.add_eq_zero_iff] at v
    rw [sub, sub, i v.1 d, j v.2 d]
  | lam _ _ i j | pi _ _ i j =>
    rw [count, Nat.add_eq_zero_iff] at v
    rw [sub, sub, i v.1 d, j v.2 (up d)]

theorem drop (v : count 0 m = 0) (f : Tm S) : m.inst f = m.ren Nat.pred := by
  rw [inst, ren_as_sub]
  apply agreeExcept v
  rintro (_ | i) h
  · exact (h rfl).elim
  rfl

theorem independent (e : S) (n : NF X) (v : count 0 X = 0) : GoodType e 0 X := by
  change Meets 0 (X.inst _) (X.inst _)
  rw [drop v, drop v]
  exact noReduction (n.ren _)

def uses : Tm S → Nat
  | lam _ b => count 0 b
  | _ => 0

end FrontierResearch.PredicateUse
