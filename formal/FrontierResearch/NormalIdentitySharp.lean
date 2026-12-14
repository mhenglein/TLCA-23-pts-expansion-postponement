import FrontierResearch.NormalIdentity

namespace FrontierResearch.NormalIdentity
open Tm Regular ContextStep
open HeadCall (CanType)
open SortArgument (call five)
open Universal (Ω)
open PairWitness (nodes)
universe u v
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e : S}
  {I J U V T m : Tm S}
open Uniqueness SortArgument DeferredSort

private theorem pos (m : Tm S) : 0 < nodes m := by
  cases m <;> simp [nodes] <;> omega

/-- Ordinary sorting excludes a lambda at the root. In a product or
    application below seven nodes both children have fewer than five. -/
theorem shorter (c : Reforms P) (v : Valid P .only Γ)
    (d : D P Γ m (sort e)) (h : nodes m < 7) : R P Γ m (sort e) := by
  apply Repair.exactSort (SortArgument.infer c v d _)
  cases m with
  | sort | var => trivial
  | lam => exact (SortPaths.noLambda d).elim
  | pi x y | app x y =>
    have := pos x
    have := pos y
    simp only [nodes] at h
    exact ⟨SortArgument.small (by omega),SortArgument.small (by omega)⟩

theorem lower (c : Reforms P) (l : Lost P Γ U e) (t : Red U V) : 7 ≤ nodes V := by
  have a := l.ordinary t
  obtain ⟨_,_,_,_,_,_,_,_,_,w,_,_,no⟩ := l
  exact Nat.le_of_not_lt (fun h => no _ t (shorter c (valid w) a h))

/-- One more variable supplies the inhabitant. No weakening converse
    for arbitrary contexts or type correctness for R is assumed. -/
theorem lost (r : ContextInput.Rules P e) (w : R P Γ T (sort e))
    (t : Red T (seven e)) (bad : ¬ CanType P Γ (seven e)) :
    Lost P (T :: Γ) (sh (seven e)) e := by
  have u := t.ren Nat.succ
  refine ⟨Γ,T,_,var 0,e,e,rfl,w,r.rule e,.wk w w,u,.reduce rfl (.start w) u,?_⟩
  intro V h a
  obtain ⟨_,z,b⟩ := ContextForce.drop (valid w)
    (W := T) (m := seven e) ⟨V,h,_,a⟩
  cases fixed z
  exact bad b

/-- The negative witness has a one-step sorted predecessor, is itself
    ordinarily sorted and becomes a Lost endpoint under one weakening. -/
def Failure (P : Spec S) (e : S) :=
  ∃ Γ I, R P Γ (before e I) (sort e) ∧ Erasing.One (before e I) (seven e) ∧
    D P Γ (seven e) (sort e) ∧ ¬ CanType P Γ (seven e) ∧
    Lost P (before e I :: Γ) (sh (seven e)) e

theorem failure (r : ContextInput.Rules P e) : ¬ Test P e ↔ Failure P e := by
  constructor
  · intro h
    apply Classical.byContradiction
    intro no
    apply h
    intro Γ I w
    apply Classical.byContradiction
    intro bad
    have t := step e I
    exact no ⟨Γ,I,w,t,Subject.reduction (Subject.sound w) t.red,bad,lost r w t.red bad⟩
  · rintro ⟨_,_,w,_,_,bad,_⟩ a
    exact bad (a w)

theorem universalFailure :
    ¬ (∀ (I : Type v) (H : Spec I), EP H) ↔ Failure Ω none :=
  (not_congr NormalIdentity.universal).trans (failure ContextForce.rules)

/-- Only the expression being sorted is counted. The context and
    the annotation in the predecessor are not bounded. -/
theorem sharp : ¬ EP Delay.P ↔ Failure Delay.P () ∧
    ∀ {Δ m}, Valid Delay.P .only Δ → D Delay.P Δ m Delay.star →
      nodes m < nodes (seven ()) → R Delay.P Δ m Delay.star := by
  have f := (not_congr NormalIdentity.single).trans
    (failure ⟨trivial,fun _ => trivial⟩)
  exact ⟨fun h => ⟨f.mp h,fun v d n => shorter (functionalReforms Reflection.oneSort.1)
    v d n⟩,fun h => f.mpr h.1⟩

end FrontierResearch.NormalIdentity
