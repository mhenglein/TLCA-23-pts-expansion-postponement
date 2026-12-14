import FrontierResearch.ActualIdentityCall

namespace FrontierResearch.ActualIdentity
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules Tel Blocks prod closeProd seven sevenNF sevenFixed system wrap)
open NormalReturn (arr)
open SingleChange (SomeSort)
open ClosedReturn (Lost)
open HeadCall (CanType Recover)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e : S} {Y A C I g : Tm S}
  {σ : Nat → Tm S} {lo : Nat} {q : Tm S}

/-- The witness includes both tests on the same data. Only the
    lengths of the local target, including g and k, are bounded below. -/
def Failure (P : Spec S) (e : S) (lo : Nat) :=
  ∃ Z Γ σ,
    Tel P Z ∧ Blocks P Z Γ σ ∧ lo < Γ.length ∧ 2 ≤ Γ.length ∧
    R P Z (seven e) (sort e) ∧ (seven e).sub σ = seven e ∧
    let Y := prod Z (seven e)
    let A := old Z (seven e)
    let q := ident Y
    let C := body e Z Γ σ (seven e) (hvar Γ)
    NF Y ∧ R P [] Y (sort e) ∧ R P [] A (sort e) ∧ Red A (arr Y Y) ∧
    NF q ∧ R P [] q (arr Y Y) ∧
    SingleChange.Change P [] A (arr Y Y) C ∧
    R P [] (app (lam A C) q) (sort e) ∧ Lost P [] (C.inst q) ∧
    NF (wrap e (useAt Z Γ σ (hvar Γ))) ∧
    CanType P (Γ ++ [Y, A]) (wrap e (useAt Z Γ σ (hvar Γ))) ∧
    ¬ Recover P (Γ ++ [Y, arr Y Y]) (wrap e (useAt Z Γ σ (hvar Γ))) ∧
    ¬ Recover P (Γ ++ [Y]) (wrap e (useAt Z Γ σ q))

theorem force (r : Rules P e) (h : ¬ NormalTelescope.Seven P e lo) : Failure P e lo := by
  apply Classical.byContradiction
  intro k
  apply h
  intro Z Γ σ W V z d l x
  apply Classical.byContradiction
  intro u
  have b : ¬ SomeSort P (V :: W :: Γ) ((seven e).sub σ) := by
    rw [sevenFixed d]
    rintro ⟨_, _, g, a⟩
    cases (sevenNF e).frozen g
    exact u ⟨_, a⟩
  have n := z.normalProd (sevenNF e)
  have y := closeProd r z x
  have a := SingleChange.arrow r y (closeProd r z (copySorted r z x))
  have v := d.supply
  exact k ⟨_, _, _, z, d, l, by simp, x, sevenFixed d, n, y, a, oldRed r z x,
    .lam n .var, identity r y, change r z x v (SingleChange.lost b), typed r z x v,
    actual r z x (sevenNF e) v (SingleChange.lost b), normalWrapper v, beforeWrapper r z x v,
    fun j => b (recoverVariable r z x v j), fun j => b (recoverSupply r z x (sevenNF e) v j)⟩

theorem Failure.notEP (h : Failure P e lo) : ¬ EP P := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, d, b, _⟩ := h
  exact rootFailure d b

theorem universal (lo : Nat) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Failure system none lo :=
  ⟨fun h => force NormalTelescope.rules (fun t => h ((NormalTelescope.universalSeven lo).mpr t)),
    fun d h => d.notEP (NormalTelescope.systemEP h)⟩

theorem single (lo : Nat) : (¬ EP Delay.P) ↔ Failure Delay.P () lo :=
  ⟨fun h => force NormalTelescope.starRules (fun t => h ((NormalTelescope.singleSeven lo).mpr t)),
    Failure.notEP⟩

theorem long (lo : Nat) :
    ClosedReturn.LongTail system none lo ↔ Failure system none lo :=
  (ClosedReturn.universalLongTail.{0} lo).symm.trans (universal lo)

theorem longSingle (lo : Nat) :
    ClosedReturn.LongTail Delay.P () lo ↔ Failure Delay.P () lo :=
  (ClosedReturn.singleLongTail lo).symm.trans (single lo)

end FrontierResearch.ActualIdentity
