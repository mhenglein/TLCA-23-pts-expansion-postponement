import FrontierResearch.PredicateUseShare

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

open NormalLoss (Pinned throughTerm)
open Demand (Uses)

/-- Even a path on this particular identity call would be enough. -/
theorem noContract (r : Rules P e) (x : R P [] X (sort e)) (u : R P [X] U (sort t))
    (d : R P [] a Y) (c : Conv Y X) (l : Lost P [] (U.inst a)) :
    ¬ Walk 0 (delay X a) a := by
  intro h
  have s := instantiate u (FixedPredicate.delayId r x d c)
  have k : Walk 0 (U.inst (delay X a)) (U.inst a) := by
    apply throughTerm
    rintro (_|i)
    · exact h
    · exact .nil
  exact l .refl _ (k.sorting s)

theorem applied (v : Input P e (A :: Z) E σ) (l : Lost P [] (E.sub σ))
    (h : Red (A.sub (tail σ)) X) (g : Red (E.sub (lift (tail σ))) U)
    (x : R P [] X (sort e)) (u : R P [X] U (sort t)) :
    ¬ Walk 0 (delay X (σ 0)) (σ 0) := by
  obtain ⟨_, a, j⟩ := v.args.get .zero
  rw [sub_ren] at j
  apply noContract v.rules x u a (j.trans (.red h))
  intro B k p y
  rw [← NormalTelescope.finish E σ] at l
  exact l ((g.sub _).trans k) p y

theorem specialized (v : Input P e (A :: Z) E σ) (a : Pinned P e Z A E σ)
    (l : Lost P [] (E.sub σ)) : ¬ Walk 0 (delay (A.sub (tail σ)) (σ 0)) (σ 0) := by
  obtain ⟨X, U, _, h, g, x, u⟩ := a.instanceAt
  intro k
  have j : Red (delay (A.sub (tail σ)) (σ 0)) (delay X (σ 0)) := .app (.lam h .refl) .refl
  obtain ⟨_, w, q⟩ := k.project j
  cases (v.args.nf 0 (Nat.zero_lt_succ _)).frozen q
  exact applied v l h g x u w

theorem active (v : Input P e (A :: Z) E σ) (a : Pinned P e Z A E σ)
    (l : Lost P [] (E.sub σ)) :
    ∃ i L b, i < Z.length ∧ Uses i A ∧ tail σ i = lam L b := by
  apply Classical.byContradiction
  intro clear
  have n : NF A := by cases v.tel with | cons _ n _ => exact n
  let τ := fun j => if j < Z.length then tail σ j else var j
  have h : NF (A.sub (tail σ)) := by
    rw [scope a.formal (tail σ) τ (by intro i g; simp [τ, g])]
    apply NormalTelescope.passiveAt n
    · intro i
      unfold τ
      split
      · exact v.args.older.nf _ ‹_›
      · exact .var
    · intro i y L b eq
      unfold τ at eq
      split at eq
      · exact clear ⟨_, _, _, ‹_›, y, eq⟩
      · cases eq
  exact specialized v a l (Walk.atRoot .nil (fun k => h.frozen k) (var 0) (σ 0))

end FrontierResearch.PredicateUse
