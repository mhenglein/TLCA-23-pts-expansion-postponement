import FrontierResearch.DependentReadFactor

namespace FrontierResearch.DependentRead
open Tm Regular
open NormalTelescope (prod)
open FreshApplied (Fresh)
open SingleChange (SomeSort)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p s t : S} {A B T U : Tm S}
  {u v a b d f g h m n r w x y : Tm S} {i j k : Nat}

inductive Shift (P : Spec S) (e : S) : List (Tm S) → List (Tm S) → Prop where
  | same {Γ : _} : Shift P e Γ Γ
  | add {Γ Δ A B s : _} : Shift P e Γ Δ → Pass P e A B → R P Δ B (sort s) →
      Shift P e (A :: Γ) (B :: Δ)

theorem carry (w : Fresh P e) (x : R P Γ m T)
    (d : Shift P e Γ Δ) (r : Pass P e m n) : Reply P e Δ n T := by
  induction x generalizing Δ n with
  | ax g =>
    cases d
    cases r
    exact ⟨_, _, .sort, .nil, .ax g⟩
  | start a =>
    cases r
    cases d with
    | same => exact ⟨_, _, .id _, .nil, .start a⟩
    | add _ t b => exact ⟨_, _, t.ren _, .nil, .start b⟩
  | wk _ a i _ =>
    obtain ⟨_, p, rfl⟩ := r.left
    cases d with
    | same => exact (i .same p).wk a
    | add g _ b => exact (i g p).wk b
  | prod _ _ rule i j =>
    cases r with
    | pi a b =>
      have h := (i d a).sort
      exact ⟨_, _, .sort, .nil, .prod h (j (.add d a h) b).sort rule⟩
  | abs _ _ i j =>
    cases r with
    | lam a b =>
      have g := (j d (.pi a (.id _))).sort
      obtain ⟨_, u⟩ := domain g
      obtain ⟨_, _, t, v, y⟩ := i (.add d a u) b
      obtain ⟨_, _, k, m, rule⟩ := Pair.form (j d (.pi a t)).sort
      exact ⟨_, _, .pi a t, v.cod u, .abs y (.prod k (v.sort w m) rule)⟩
  | app _ _ i j =>
    cases r with
    | app f a => exact (i d f).apply (j d a) a
    | beta v g a =>
      exact ((i d (.lam (.id _) g)).apply (j d a) a).beta w v
  | reduce _ _ t i => exact (i d r).project t
  | conv t => cases t

theorem preserve (w : Fresh P e) (x : R P Γ m T) (r : Pass P e m n) :
    ∃ U, Red T U ∧ R P Γ n U := (carry w x .same r).finish

theorem keepSort (w : Fresh P e) (x : R P Γ m (sort s)) (r : Pass P e m n) :
    R P Γ n (sort s) := (carry w x .same r).sort

theorem sortedReduct (w : Fresh P e) (x : SomeSort P Γ m) (r : Pass P e m n) :
    SomeSort P Γ n := by
  obtain ⟨_, _, g, y⟩ := x
  obtain ⟨_, h, u⟩ := r.project g
  exact ⟨_, _, u, keepSort w y h⟩

end FrontierResearch.DependentRead
