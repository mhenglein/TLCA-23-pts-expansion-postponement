import FrontierResearch.RigidPrefixEnv

namespace FrontierResearch.RigidPrefix
open Tm Regular
open NormalTelescope (prod)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z : List (Tm S)} {q s t o : S} {A B T U : Tm S}
  {u v a b d f g h m n r x y z : Tm S} {ρ : Nat → Nat} {i j k l : Nat}

theorem Reply.beta (x : Reply P k Γ (app (lam A b) a) T) (h : Ready P k A b a) :
    Reply P k Γ (b.inst a) T := by
  obtain ⟨_, j, _, l, g⟩ := x
  obtain ⟨_, t, y⟩ := h.here g
  exact ⟨_, j, _, l.trans t, y⟩

theorem applyCall (i : ∀ {g}, Mark P k f g → Reply P k Γ g (pi A B))
    (j : ∀ {b}, Mark P k a b → Reply P k Γ b A) (r : Mark P k (app f a) n) :
    Reply P k Γ n (B.inst a) := by
  cases r with
  | app g t => exact (i g).apply (j t) t
  | beta v g t => exact ((i (.lam (.id _) g)).apply (j t) t).beta (v.red .refl g.red t.red)

theorem carry (x : R P Z m T) (d : Env P k Z Δ ρ)
    (r : Mark P k (m.ren ρ) n) : Reply P k Δ n (T.ren ρ) := by
  induction x generalizing k Δ ρ n with
  | ax g =>
    cases r
    exact ⟨_, .sort, _, .same, d.valid.sorts g⟩
  | start a =>
    cases r
    obtain ⟨_, t, b⟩ := d.get .zero
    exact ⟨_, t, _, .same, b⟩
  | wk _ _ i _ =>
    rw [ren_ren] at r ⊢
    exact i d.older r
  | prod _ _ rule i j =>
    cases r with
    | pi a b =>
      have v := (i d a).sort
      exact ⟨_, .sort, _, .same, .prod v (j (d.up a v) b).sort rule⟩
  | abs _ _ i j =>
    cases r with
    | lam a b =>
      have g := (j d (.pi a (.id _))).sort
      obtain ⟨_, u⟩ := domain g
      obtain ⟨_, t, _, v, y⟩ := i (d.up a u) b
      obtain ⟨_, _, l, m, rule⟩ := Pair.form (j d (.pi a t)).sort
      obtain ⟨_, o, z, q⟩ := v.test m
      exact ⟨_, .pi a t, _, q.cod, .abs (.reduce rfl y o) (.prod l z rule)⟩
  | app _ _ i j =>
    rw [ren_inst]
    exact applyCall (fun g => i d g) (fun u => j d u) r
  | reduce _ _ t i => exact (i d r).project (t.ren ρ)
  | conv t => cases t

theorem Mark.preserve (r : Mark P k m n) (x : R P Γ m T) :
    ∃ U, Red T U ∧ R P Γ n U := by
  have a : Mark P k (m.ren _root_.id) n := by rwa [Spines.renId]
  have g := (carry x (initial (valid x)) a).finish
  rwa [Spines.renId] at g

theorem Mark.sorting (r : Mark P k m n) (x : R P Γ m (Tm.sort s)) :
    R P Γ n (Tm.sort s) := by
  obtain ⟨_, t, y⟩ := r.preserve x
  rwa [t.fromSort] at y

end FrontierResearch.RigidPrefix
