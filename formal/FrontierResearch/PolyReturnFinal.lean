import FrontierResearch.PolyReturnControl

namespace FrontierResearch.PolyReturn
open Tm Regular
open NormalTelescope (Tel prod closed system)
open SingleChange (SomeSort)
open TwoActual (Input)
open ClosedReturn (Lost)
open FreshApplied (Fresh)
open Delay (advance)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p s t : S}
  {A L X T I E g b a d m n z : Tm S} {σ : Nat → Tm S} {i j k l lo : Nat}

open NormalTelescope (Blocks seven)
open VisibleArgument (Position Suffix Obstruction)
open TwoActual (sample)

theorem missNine (w : Fresh P e) (v : Input P e Z E σ)
    (h : R P [] (advance 6 (sample e lo Z E σ)) (sort e))
    (n : ¬ R P [] (advance 9 (sample e lo Z E σ)) (sort e)) :
    MissSecond P e Z σ E := by
  obtain ⟨g, u⟩ := ClosedReturn.runTyped v.rules v.tel v.args
  have t : ClosedReturn.Data P e (prod Z (sort e)) (ClosedReturn.run Z σ)
      (NormalTelescope.abs Z E) := ⟨v.base, g, v.fn, u, v.tel.normalAbs v.normal⟩
  apply sixMiss w v.tel v.args t
  rw [DependentDomain.sixEq v.rules t]
  exact fun d => n ((v.after 2 h).1.mpr ⟨_, d⟩)

/-- A critical position in the original two-block supply, with an
    earlier closed lambda actually used by its declaration. -/
def Failure (P : Spec S) (e : S) (lo : Nat) :=
  ∃ Z Γ σ i T b L, Tel P Z ∧ Blocks P Z Γ σ ∧ lo < Γ.length ∧ 2 ≤ Γ.length ∧
    R P Z (seven e) (sort e) ∧ Lost P Γ ((seven e).sub σ) ∧
    Position Z σ (seven e) id i T b L ∧ Suffix L ∧
    SomeSort P Γ (L (app (lam (T.sub σ) b) (σ i))) ∧ Lost P Γ (L (b.inst (σ i))) ∧
    Obstruction P Γ (σ i) (T.sub σ) b ∧
    (¬ Accept P e Γ (σ i) (T.sub σ)) ∧ (¬ Simple e (T.sub σ)) ∧ 0 < i ∧
    ∃ j X m, i < j ∧ Γ.length ≤ j ∧ j < Z.length ∧ Demand.Uses j T ∧ σ j = lam X m

theorem force (w : Fresh P e) (h : VisibleArgument.Failure P e lo) : Failure P e lo := by
  obtain ⟨_, _, _, z, d, l, g, x, _, k, _, _, _, _, _, _, p, s, a, t, y⟩ := h
  obtain ⟨u, v⟩ := missed w y
  exact ⟨_, _, _, _, _, _, _, z, d, l, g, x, k, p, s, a, t, y, u, v,
    VisibleArgument.indices z d g p y⟩

theorem Failure.notEP (h : Failure P e lo) : ¬ EP P := by
  obtain ⟨_, _, _, _, _, _, _, z, d, _, _, x, k, _⟩ := h
  intro ep
  obtain ⟨_, _, r, v⟩ := NormalTelescope.ordinaryInstance ep z x (NormalTelescope.sevenNF e) d.supply
  exact k r _ v

theorem universal (lo : Nat) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Failure system none lo :=
  ⟨fun h => force FreshApplied.omega ((VisibleArgument.universal lo).mp h),
    fun h t => h.notEP (NormalTelescope.systemEP t)⟩

theorem single (lo : Nat) : (¬ EP Delay.P) ↔ Failure Delay.P () lo :=
  ⟨fun h => force FreshApplied.star ((VisibleArgument.single lo).mp h), Failure.notEP⟩

end FrontierResearch.PolyReturn
