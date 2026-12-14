import FrontierResearch.PredicateUseLinear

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

theorem distinct (p : ρ k ≠ ψ k) (v : m.ren ρ = m.ren ψ) : count k m = 0 := by
  have q {k} {ρ ψ : Nat → Nat} (p : ρ k ≠ ψ k) : under ρ (k+1) ≠ under ψ (k+1) :=
    Nat.succ_ne_succ_iff.mpr p
  induction m generalizing k ρ ψ with
  | var i =>
    rw [ren, ren] at v
    simp only [count, if_neg (show i ≠ k from by rintro rfl; exact p (Tm.var.inj v))]
  | sort => rfl
  | app _ _ i j =>
    rw [ren, ren] at v
    rw [count, i p (Tm.app.inj v).1, j p (Tm.app.inj v).2]
  | lam _ _ i j =>
    rw [ren, ren] at v
    rw [count, i p (Tm.lam.inj v).1, j (q p) (Tm.lam.inj v).2]
  | pi _ _ i j =>
    rw [ren, ren] at v
    rw [count, i p (Tm.pi.inj v).1, j (q p) (Tm.pi.inj v).2]

theorem outside (d : R P Γ m T) (l : Γ.length ≤ k) : count k m = 0 := by
  apply distinct (ρ := id) (ψ := fun i => if i = k then k+1 else i)
  · simp
  rw [ren_as_sub, ren_as_sub]
  exact scope d _ _ (fun i h => by simp [show i ≠ k by omega])

theorem closedCount (d : R P [] m T) : count k m = 0 := outside d (Nat.zero_le _)

theorem countAbs (z : Tel P Z) (m : Tm S) : count 0 (abs Z m) = count Z.length m := by
  induction z generalizing m with
  | nil => rfl
  | cons _ _ x j => rw [abs, j, count, outside x (Nat.le_refl _), Nat.zero_add]; rfl

theorem countPredicate (e : S) (A F a : Tm S) :
    uses (PredicateBinder.predicate e A F a) =
      1 + count 0 A + count 0 F + count 0 a := by
  simp only [PredicateBinder.predicate, uses, applyTo, count, if_true]

theorem directCount (r : Rules P e) (x : R P [] A (sort e)) (c : R P [A] C (sort t))
    (y : R P [] a Y) :
    uses (PredicateBinder.predicate e A (PredicateBinder.family e A C) a) = 1 := by
  rw [countPredicate, closedCount x, closedCount (PredicateBinder.familyTy r x c), closedCount y]

end FrontierResearch.PredicateUse
