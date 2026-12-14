import FrontierResearch.NormalLossFast

namespace FrontierResearch.NormalLoss
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalTelescope (Rules closed)
open TwoActual (Input Seed top Six)
open ClosedReturn (identity Lost)
open PrincipalSupply (question)
open Delay (advance)
open DependentDomain (fixed)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e p q : S} {A E g b a d m n z : Tm S}
  {σ : Nat → Tm S} {j k l lo : Nat}

open ContextStep (underOne)

theorem maskedDev (n : NF A) (b : NF E) (e : S) :
    advance 2 (masked A E (identity e)) = E := by
  have u : NF (underOne E) := b.ren _
  have g : dev (app (app (sh (identity e)) (sh A)) (var 0)) =
      app (ActualIdentity.ident (sh A)) (var 0) := by
    change app (ActualIdentity.ident (dev (sh A))) (var 0) = _
    rw [fixed (n.ren _)]
  rw [masked, advance, Functions.commutesAt _ (by intro _ _ eq; cases eq),
    g, fixed u, advance, Functions.commutesAt _ (by intro _ _ eq; cases eq),
    fixed u, advance]
  exact ContextStep.cancel E

theorem fast (v : Input P e (A :: Z) E σ) (only : ∀ p : S, p = e)
    (p : PrefixSorted P A E σ) :
    advance 3 (top e (openQ e (A :: Z) (masked A E (var Z.length)) σ)) =
      question e (A :: Z) E σ := by
  obtain ⟨q, a⟩ := domain (inputPrefix v).typed
  cases only q
  rw [advance, top, dev, fixed (fastSeed v only p).norm, fixed (ClosedReturn.fixed v.rules).2.1,
    plug v (fastFormal v a).1, maskedPlug v, iterate v]
  cases v.tel with
  | cons _ n _ => rw [maskedDev n v.normal]

theorem edgeThree (v : Input P e (A :: Z) E σ) (only : ∀ p : S, p = e)
    (p : PrefixSorted P A E σ) (l : Lost P [] (E.sub σ)) :
    ∃ m, Seed P e m ∧ Edge P e 2 m := by
  refine ⟨_, fastSeed v only p, startTwo (fastSeed v only p), ?_, ?_⟩
  · rw [fast v only p]; exact PrincipalSupply.questionNF v
  · rw [fast v only p, TwoActual.noSort]
    exact fun h => TwoActual.noSort.mp l (recover v v.typed h)

/-- At some last argument the shorter product succeeds. No assumption
    on the recovered sort or on a normal form of the specialization. -/
theorem boundary (r : Rules P e) (h : ¬ Six P e lo) :
    ∃ A Z E σ, Input P e (A :: Z) E σ ∧ PrefixSorted P A E σ ∧ Lost P [] (E.sub σ) := by
  apply Classical.byContradiction
  intro no
  apply h
  apply (TwoActual.sixth r lo).mp
  intro Z E σ z x n a
  induction Z generalizing E σ with
  | nil =>
    rw [closed x]
    exact ⟨_, _, .refl, x⟩
  | cons A Z j =>
    have v : Input P e (A :: Z) E σ := ⟨r, z, x, n, a⟩
    have u := inputPrefix v
    have d := j u.tel u.typed u.normal u.args
    exact Classical.byContradiction fun k => no ⟨_, _, _, _, v, d, TwoActual.noSort.mpr k⟩

end FrontierResearch.NormalLoss
