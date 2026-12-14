import FrontierResearch.PenultimateInsert

namespace FrontierResearch.Penultimate
open Tm Regular
open NormalTelescope (Rules Tel Supply feed closeProd abs seven sevenNF closeAbs Blocks dummy
  dummySort arrSub)
open ExtraArgument.Fixed (NF)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e t : S} {E : Tm S}
  {a d f g h n r x z : Tm S} {σ τ : Nat → Tm S} {i k : Nat}

theorem feedEq (k : ∀ i, i < Z.length → τ i = σ i) (f : Tm S) :
    feed Z τ f = feed Z σ f := by
  induction Z generalizing σ τ with
  | nil => rfl
  | cons _ _ ih =>
    rw [feed, feed, k 0 (Nat.zero_lt_succ _)]
    exact congrArg (fun t => app t _) (ih (fun i h => k (i+1) (Nat.succ_lt_succ h)))

theorem specialize (k : Added Z σ τ (abs Z E)) : (spine Z).sub τ = applied Z σ E := by
  rw [spine, NormalTelescope.feedSub, sub, k.2]
  exact feedEq k.1 _

theorem realize (r : Rules P e) (z : Tel P Z) (d : Blocks P Z Γ σ)
    (x : R P Z E (sort e)) (n : NF E) :
    ∃ τ, Blocks P (source Z e) Γ τ ∧ Added Z σ τ (abs Z E) ∧
      (spine Z).sub τ = applied Z σ E := by
  have t := z.valid.sorts r.ax
  obtain ⟨_, h, g⟩ := added z d (closeProd r z t) (z.normalAbs n) (closeAbs r z x t)
  exact ⟨_, h, g, specialize g⟩

/-- The two presentations differ by moving the constant arrow into
    the normal abstraction. Both receive the identical actuals. -/
def left (Z : List (Tm S)) (σ : Nat → Tm S) (e : S) :=
  dummy e (applied Z σ (seven e))

def right (Z : List (Tm S)) (σ : Nat → Tm S) (e : S) :=
  applied Z σ (dummy e (seven e))

def meet (e : S) := dummy e (seven e)

structure Pairing (P : Spec S) (Γ Z : List (Tm S)) (σ : Nat → Tm S) (e : S) : Prop where
  first : R P Γ (applied Z σ (seven e)) (sort e)
  dom : R P Γ (left Z σ e) (sort e)
  actual : R P Γ (right Z σ e) (sort e)
  fst : TwinStream.Head (applied Z σ (seven e)) (seven e)
  snd : TwinStream.Head (right Z σ e) (meet e)
  step : Red (left Z σ e) (meet e)
  normal : NF (meet e)

theorem pair (r : Rules P e) (z : Tel P Z) (d : Supply P Z Γ σ)
    (x : R P Z (seven e) (sort e)) (f : (seven e).sub σ = seven e) :
    Pairing P Γ Z σ e := by
  have a := appliedTyped r z d x
  have t := appliedHead r z x σ
  rw [f] at t
  have k := appliedHead r z (dummySort r x) σ
  unfold dummy at k
  rw [arrSub, f] at k
  exact ⟨a, dummySort r a, appliedTyped r z d (dummySort r x), t, k,
    .pi .refl (t.red.ren _), .pi .sort ((sevenNF _).ren _)⟩

end FrontierResearch.Penultimate
