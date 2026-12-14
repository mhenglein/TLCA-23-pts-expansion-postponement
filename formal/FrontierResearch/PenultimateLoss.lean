import FrontierResearch.PenultimateLift

namespace FrontierResearch.Penultimate
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules Tel seven sevenNF Blocks)
open HeadCall (CanType)
open SingleChange (SomeSort)
open ClosedReturn (Lost)
open VisibleArgument (Obstruction)
open InteriorSupply (stage ann inner residual before)
open SortArgument (five)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p t : S} {Y : Tm S}
  {u v d g h m r w x z : Tm S} {σ : Nat → Tm S} {j k l : Nat}

theorem failedFive (r : Rules P e) (p : Pairing P Γ Z σ e)
    (h : ¬ CanType P Γ (seven e)) : ¬ CanType P (right Z σ e :: Γ) (five e) := by
  intro w
  have t := SortArgument.readResult r.toRules p.actual p.snd w
  rw [inst_ren_succ] at t
  obtain ⟨_, k, v⟩ := t
  cases (sevenNF e).frozen k
  exact h v

theorem failedSeven (r : Rules P e) (p : Pairing P Γ Z σ e)
    (h : ¬ CanType P Γ (seven e)) : ¬ CanType P (target Γ Z σ e) (seven e) := by
  rintro ⟨_, t⟩
  obtain ⟨_, _, _, x, _⟩ := Pair.appInv t
  have j := Thin.drop (valid (Has.start p.actual)) x (m := five e) .refl
  rw [Thin.lower] at j
  exact failedFive r p h ⟨_, j⟩

theorem lostFinal (z : Tel P (Y :: Z)) (d : Blocks P (Y :: Z) Γ σ)
    (g : 2 ≤ Γ.length) (h : ¬ CanType P Γ (seven e)) :
    Lost P Γ (stage [Y] σ (seven e)) := by
  apply SingleChange.lost
  intro u
  change SomeSort P Γ (stage ([] ++ [Y]) σ (seven e)) at u
  rw [before] at u
  have k : ¬ Obstruction P Γ (σ 0) (ann [] σ Y) (inner [] σ (seven e)) := by
    intro w
    obtain ⟨_, j, eq⟩ := InteriorSupply.position [] Y (seven e) Z σ id
    rw [← eq] at w
    exact Nat.lt_irrefl 0 (VisibleArgument.indices z d g j w).1
  have v := VisibleArgument.Swap.sort (VisibleArgument.contract
    (d.supply.nf 0 (Nat.zero_lt_succ _)) k) u
  change SomeSort P Γ ((inner [] σ (seven e)).inst (σ (List.length ([] : List (Tm S))))) at v
  rw [InteriorSupply.contractum] at v
  obtain ⟨_, _, t, x⟩ := v
  have l : residual [] σ (seven e) = seven e := by
    change (seven e).sub σ = seven e
    simp only [seven, five, sh, sub, ren, lift, Tm.under, d.fixed g, d.fixed (show 0 < Γ.length by omega)]
  rw [l] at t
  cases (sevenNF e).frozen t
  exact h ⟨_, x⟩

end FrontierResearch.Penultimate
