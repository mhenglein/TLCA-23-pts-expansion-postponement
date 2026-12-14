import FrontierResearch.ResidualCallEnv

namespace FrontierResearch.ResidualCall
open Tm Regular
open NormalTelescope (prod)
open SingleChange (SomeSort)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z : List (Tm S)} {p q s t o : S} {A B T U : Tm S}
  {u v a b d f g h m n r x y z : Tm S} {ρ : Nat → Nat} {i j k l : Nat} {H : Source S}

theorem applyCall (k : Returns P H) (d : MapTo P .ordinary Γ Δ var)
    (f₀ : D P Γ f (pi A B)) (a₀ : D P Γ a A)
    (i : ∀ {g}, Mark P H Γ f g → Reply P H Γ Δ g (pi A B))
    (j : ∀ {b}, Mark P H Γ a b → Reply P H Γ Δ b A) (r : Mark P H Γ (app f a) n) :
    Reply P H Γ Δ n (B.inst a) := by
  cases r with
  | app g t => exact (i g).apply (j t) t f₀ a₀
  | beta v g t =>
    have z := (i (.lam (.id _) g)).apply (j t) t f₀ a₀
    exact z.beta k ((v.red .refl g.red t.red).change d)

theorem carry (k : Returns P H) (x : R P Z m T)
    (d : Env P H Z Γ Δ ρ) (r : Mark P H Γ (m.ren ρ) n) : Reply P H Γ Δ n (T.ren ρ) := by
  induction x generalizing Γ Δ ρ n with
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
  | prod h _ rule i j =>
    cases r with
    | pi a b =>
      have v := (i d a).sort
      exact ⟨_, .sort, _, .same, .prod v (j (d.up h a v) b).sort rule⟩
  | abs _ p i j =>
    cases r with
    | lam a b =>
      obtain ⟨_, orig⟩ := domain p
      have g := (j d (.pi a (.id _))).sort
      obtain ⟨_, u⟩ := domain g
      obtain ⟨_, t, _, v, y⟩ := i (d.up orig a u) b
      obtain ⟨_, _, l, m, rule⟩ := Pair.form (j d (.pi a t)).sort
      obtain ⟨_, o, z, q⟩ := v.test m
      exact ⟨_, .pi a t, _, q.cod (Subject.sound u), .abs (.reduce rfl y o) (.prod l z rule)⟩
  | app f a i j =>
    rw [ren_inst]
    exact applyCall k d.change (d.sound f) (d.sound a) (fun g => i d g) (fun u => j d u) r
  | reduce _ y t i => exact (i d r).project (t.ren ρ) (d.sound y)
  | conv t => cases t

theorem preserve (k : Returns P H) (x : R P Γ m T) (r : Mark P H Γ m n) :
    ∃ U, Red T U ∧ R P Γ n U := by
  have a : Mark P H Γ (m.ren id) n := by rwa [Spines.renId]
  have g := (carry k x (initial (valid x)) a).finish
  rwa [Spines.renId] at g

theorem keepSort (k : Returns P H) (x : R P Γ m (sort s)) (r : Mark P H Γ m n) :
    R P Γ n (sort s) := by
  obtain ⟨_, t, y⟩ := preserve k x r
  rwa [t.fromSort] at y

theorem keepSome (k : Returns P H) (x : SomeSort P Γ m) (r : Mark P H Γ m n)
    (d : D P Γ m T) : SomeSort P Γ n := by
  obtain ⟨_, _, g, y⟩ := x
  obtain ⟨_, h, u⟩ := r.project g d
  exact ⟨_, _, u, keepSort k y h⟩

end FrontierResearch.ResidualCall
