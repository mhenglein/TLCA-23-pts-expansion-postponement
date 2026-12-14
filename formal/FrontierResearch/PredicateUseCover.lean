import FrontierResearch.PredicateUseType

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

def atDepth (f : Tm S) : Nat → Nat → Tm S
  | 0 => single f
  | k+1 => lift (atDepth f k)

theorem here (x : R P [] f T) (k : Nat) : atDepth f k k = f := by
  induction k with
  | zero => rfl
  | succ k j => rw [atDepth, lift, j, closedRen x]

theorem there (f g : Tm S) (h : i ≠ k) : atDepth f k i = atDepth g k i := by
  induction k generalizing i with
  | zero => cases i with
    | zero => exact (h rfl).elim
    | succ => rfl
  | succ k j =>
    cases i with
    | zero => rfl
    | succ i => rw [atDepth, atDepth, lift, lift, j (by omega)]

def GoodType (e : S) (k : Nat) (X : Tm S) :=
  Meets k (X.sub (atDepth (before e) k)) (X.sub (atDepth (after e) k))

/-- Every use of the distinguished variable has at least its type argument.
    Later arguments and annotations are checked recursively. -/
inductive Covered (e : S) : Nat → Tm S → Prop where
  | var {i k : Nat} : i ≠ k → Covered e k (.var i)
  | sort {s : S} {k : Nat} : Covered e k (.sort s)
  | enter {k : Nat} {X : Tm S} : GoodType e k X → Covered e k (.app (.var k) X)
  | app {f a : Tm S} {k : Nat} : Covered e k f → Covered e k a → Covered e k (.app f a)
  | lam {X b : Tm S} {k : Nat} : Covered e k X → Covered e (k+1) b → Covered e k (.lam X b)
  | pi {X b : Tm S} {k : Nat} : Covered e k X → Covered e (k+1) b → Covered e k (.pi X b)

theorem Covered.link (r : Rules P e) (v : Covered e k m) :
    Link k (m.sub (atDepth (before e) k)) (m.sub (atDepth (after e) k)) := by
  induction v with
  | var h => rw [sub, sub, there (before e) (after e) h]; exact .same _
  | sort => exact .same _
  | enter t =>
    rw [sub, sub, sub, sub, here (PredicateBinder.both r).1, here (PredicateBinder.both r).2]
    exact applyType _ t
  | app _ _ i j => exact i.app j
  | lam _ _ i j => exact i.lam j
  | pi _ _ i j => exact i.pi j

theorem covered (r : Rules P e) (v : PairData P e p₀ I L) (h : Head p₀ (lam A b))
    (z : Covered e 0 b) : SomeSort P [] L := body r v h (z.link r)

theorem GoodType.closed (e : S) (x : R P [] X T) (n : NF X) : GoodType e k X := by
  unfold GoodType
  rw [NormalTelescope.closed x, NormalTelescope.closed x]
  exact fixed x n

end FrontierResearch.PredicateUse
