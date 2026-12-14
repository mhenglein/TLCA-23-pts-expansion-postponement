import FrontierResearch.PenultimateUnique

namespace FrontierResearch.Penultimate
open Tm Regular
open NormalTelescope (Tel abs seven sevenNF Blocks dummy)
open HeadCall (CanType)
open FreshApplied (Fresh)
open InteriorSupply (ann inner)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p t : S} {A Y U W M : Tm S}
  {a c d h m n r w x z : Tm S} {σ τ δ : Nat → Tm S} {k : Nat}

/-- Keep the failure in the target as well as the concrete
    crossing and the unique normal return at x. -/
structure Seed (P : Spec S) (e : S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  tel : Tel P Z
  blocks : Blocks P Z Γ σ
  length : 2 ≤ Γ.length
  sorted : R P Z (seven e) (sort e)
  same : (seven e).sub σ = seven e
  lost : ¬ CanType P Γ (seven e)

def Lifted (P : Spec S) (e : S) (Z Γ : List (Tm S)) (σ τ : Nat → Tm S) :=
  let M := applied Z σ (seven e)
  let U := spine Z
  let Y := binder e U
  let A := dummy e U
  let Ψ := target Γ Z σ e
  let δ := lift (lift τ)
  Added Z σ τ (abs Z (seven e)) ∧ Blocks P (source Z e) Γ τ ∧ U.sub τ = M ∧
    Pairing P Γ Z σ e ∧ Unique P Γ (right Z σ e) e ∧
    Fixed P e Ψ (source Z e) δ Y A ∧
    ann [Y] δ A = dummy e (twice M) ∧
    inner [Y] δ (seven e) = innerBody e (twice M) ∧
    R P Ψ (app (call e (twice M)) (var 0)) (sort e) ∧
    Seed P e (large Z e) Ψ δ

theorem raise (w : Fresh P e) (h : Seed P e Z Γ σ) :
    ∃ τ, Lifted P e Z Γ σ τ := by
  obtain ⟨τ, d, k, eq⟩ := realize w.base h.tel h.blocks h.sorted (sevenNF e)
  have p := pair w.base h.tel h.blocks.supply h.sorted h.same
  have t := enlarge w.base d p eq
  have c : Conv (right Z σ e) (dummy e (applied Z σ (seven e))) :=
    (Conv.red p.snd.red).trans (.symm (.red p.step))
  have a := entered w.base p.first p.actual c
  have z := largeTel w.base h.tel
  have x := largeTyped w.base h.tel
  have n := failedSeven w.base p h.lost
  have r : 2 ≤ (target Γ Z σ e).length := by simp [target, endWith]
  have m := enteredAt (τ := τ) (U := spine Z) w.base (W := right Z σ e)
    (by rw [eq]; exact p.first) p.actual (by rw [eq]; exact c)
  rw [eq] at m
  refine ⟨τ, k, d, eq, p, unique w.base p h.lost,
    fixed (Y := binder e (spine Z)) (A := dummy e (spine Z)) (Z := source Z e) w z x t r n m,
    ?_, ?_, a, z, t, r, x, rfl, n⟩
  · rw [annEq, eq]
  · rw [innerEq, eq]

end FrontierResearch.Penultimate
