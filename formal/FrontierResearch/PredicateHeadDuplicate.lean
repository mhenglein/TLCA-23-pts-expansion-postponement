import FrontierResearch.PredicateHeadDemand

namespace FrontierResearch.PredicateHead
open Tm Regular
open NormalTelescope (dummy)
open Spines (feed)
open TwinStream (Head)
open PredicateBinder (PairData before after delay)
open PredicateUse (Link count)
universe u
variable {S : Type u} {P : Spec S} {e p q s t : S} {A L X I F : Tm S}
  {p₀ u v a b c f g h m n w x y z : Tm S} {args rest : List (Tm S)} {i j k l : Nat}

/-- Count before substituting. The head occurrence and a carried
    occurrence of the same parameter are distinct. -/
def Duplicate (e : S) (X F a : Tm S) :=
  ∃ A b args w, Head F (lam A b) ∧ Head b (feed (var 0) args) ∧
    w ∈ args ∧ 0 < count 0 w ∧ 2 ≤ count 0 (feed (var 0) args) ∧
    ¬ Link 0 (w.sub (left e X a)) (w.sub (right e a))

theorem duplicate (h : Active e X F a) (f₀ : count 0 F = 0) (a₀ : count 0 a = 0) :
    Duplicate e X F a := by
  rcases h with ⟨_, p⟩ | ⟨A, b, k, c⟩
  · have q := preserve p.red f₀
    simp [appendCount, count] at q
  have y := (Nat.add_eq_zero_iff.mp (show count 0 A + count 1 b = 0 from preserve k.red f₀)).2
  rcases c with ⟨_, z⟩ | ⟨args, z, q⟩
  · have u := preserve z.red y
    simp [appendCount, count] at u
  rcases q with m | ⟨w, s, l⟩
  · rw [PredicateUse.drop a₀, PredicateUse.drop a₀] at m
    exact (m (.same _)).elim
  have z₀ := preserve z.red y
  rw [appendCount] at z₀
  have y₁ := lowerCount s 1
  have y₀ : count 0 w ≠ 0 := by
    intro g
    apply l
    unfold left right
    rw [twoEq w (before e) (after e) (delay _ _) (a.inst (after e)) g (by omega)]
    exact .same _
  refine ⟨_, _, _, _, k, z, s, Nat.pos_of_ne_zero y₀, ?_, l⟩
  have t := lowerCount s 0
  rw [appendCount, show count 0 (var 0 : Tm S) = 1 by rfl]
  omega

theorem leftLam (h : Head (app f a) (lam A b)) : ∃ D c, Head f (lam D c) := by
  generalize eq : app f a = m at h
  generalize el : lam A b = n at h
  induction h generalizing f with
  | nil => cases eq; cases el
  | cons s _ i =>
    cases eq
    cases el
    cases s with
    | root => exact ⟨_, _, .nil⟩
    | left p =>
      obtain ⟨_, _, g⟩ := i rfl rfl
      exact ⟨_, _, .cons p g⟩

theorem lambdaActual (v : PairData P e p₀ I L) (h : Top e p₀ X F a)
    (m : Duplicate e X F a) : ∃ D c, Head (a.inst (after e)) (lam D c) := by
  obtain ⟨_, _, args, _, f, j, p, _⟩ := m
  have t := suffix (residual h f j).2 v.exposes
  generalize a.inst (after e) = y at t ⊢
  have k : (args.map (·.sub (right e a))).length > 0 :=
    by rw [List.length_map]; exact List.length_pos_of_mem p
  generalize args.map (·.sub (right e a)) = xs at t k
  suffices ∀ (l : List (Tm S)) (f : Tm S), l.length > 0 →
      Head (feed f l) (dummy e L) → ∃ D c, Head f (lam D c) from this xs y k t
  intro l
  induction l with
  | nil => intro _ g; cases g
  | cons x rest i =>
    intro f _ z
    cases rest with
    | nil =>
      obtain ⟨_, _, g, _⟩ := PredicateUse.inspect (f := f) (a := x) z
      exact ⟨_, _, g⟩
    | cons b rest =>
      obtain ⟨_, _, g⟩ := i (app f x) (by simp) z
      exact leftLam g

end FrontierResearch.PredicateHead
