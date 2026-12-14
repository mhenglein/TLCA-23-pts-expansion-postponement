import FrontierResearch.PredicateHeadFree

namespace FrontierResearch.PredicateHead
open Tm Regular
open NormalTelescope (Rules)
open Spines (feed)
open TwinStream (Head)
open PredicateBinder (PairData before after)
open PredicateUse (Link)
open ClosedReturn (Lost)
open FixedPredicate (two)
universe u
variable {S : Type u} {P : Spec S} {e p q t : S} {A L X Y W I F : Tm S}
  {p₀ u v a b d f h r w z : Tm S} {args : List (Tm S)} {σ : Nat → Tm S} {i k : Nat}

/-- Nested head use of the parameter, or use of the actual either
    at a non-linkable argument or with a non-linkable residual. -/
def Active (e : S) (X F a : Tm S) :=
  (∃ args, Head F (feed (var 0) args)) ∨
  ∃ A b, Head F (lam A b) ∧
    ((∃ args, Head b (feed (var 1) args)) ∨
     ∃ args, Head b (feed (var 0) args) ∧
       (¬ Link 0 (a.inst (before e)) (a.inst (after e)) ∨
       ∃ w ∈ args, ¬ Link 0 (w.sub (left e X a)) (w.sub (right e a))))

theorem active (r : Rules P e) (v : PairData P e p₀ I L)
    (d : SoundBelow P [] p₀) (lost : Lost P [] L) (h : Top e p₀ X F a) : Active e X F a := by
  obtain ⟨_, _, f, _⟩ := PredicateUse.inspect (suffix h.imm v.exposes)
  rcases splitLam (σ := single (after e)) f with ⟨A, b, k⟩ | w
  · refine .inr ⟨_, _, k, ?_⟩
    rcases splitPi (suffix (h.immediateBody k) v.exposes) with ⟨Y, W, p⟩ | z
    · exact (TwoActual.noSort.mp lost (product r v d h (k.red.trans (.lam .refl p.red)))).elim
    obtain ⟨i, args, u, z⟩ := z
    match i with
    | 0 =>
      refine .inr ⟨args, z, ?_⟩
      by_cases t : Link 0 (a.inst (before e)) (a.inst (after e))
      · exact .inr (survivor r v lost h k z t)
      exact .inl t
    | 1 => exact .inl ⟨_, z⟩
    | i+2 =>
      apply (u i).elim
      simp only [right, two, lift, inst_ren_succ, single]
  exact .inl (unique w)

theorem needed (r : Rules P e) (v : PairData P e p₀ I L) (d : SoundBelow P [] p₀)
    (lost : Lost P [] L) : ∃ X F a, Top e p₀ X F a ∧ Active e X F a := by
  obtain ⟨_, _, _, q⟩ := first r v d lost
  exact ⟨_, _, _, q, active r v d lost q⟩

end FrontierResearch.PredicateHead
