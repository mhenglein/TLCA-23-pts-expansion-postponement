import FrozenEnv

namespace FrontierResearch.Frozen
open Tm Regular
open NormalTelescope (applyConv)
open Uniqueness (piParts)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {G Γ Δ Z : List (Tm S)} {s t : S} {A B X Y T U V W F : Tm S}
  {u v a b c f g h n r x y z m : Tm S} {σ τ : Nat → Tm S} {i j l : Nat}
open Uniqueness (view)
open ResidualCall (Source Site call reflMap)
variable {H : Source S} {d M N : Tm S} {ρ : Nat → Nat} {p q o : S}

theorem applyCall (k : Returns P G H) (d : Shift P G Γ Δ var)
    (f₀ : D P (Γ ++ G) f (pi A B)) (a₀ : D P (Γ ++ G) a A)
    (i : ∀ {g}, Mark P G H Γ f g → Reply P G H Γ Δ g (pi A B))
    (j : ∀ {b}, Mark P G H Γ a b → Reply P G H Γ Δ b A) (r : Mark P G H Γ (app f a) n) :
    Reply P G H Γ Δ n (B.inst a) := by
  cases r with
  | app g t => exact (i g).apply (j t) t f₀ a₀
  | beta v g t =>
    have z := (i (.lam (.id _) g)).apply (j t) t f₀ a₀
    exact z.beta k ((v.red .refl g.red t.red).change d)

theorem carry (k : Returns P G H) (x : R P Z m T)
    (d : Env P G H Z Γ Δ ρ) (r : Mark P G H Γ (m.ren ρ) n) : Reply P G H Γ Δ n (T.ren ρ) := by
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

theorem preserve (k : Returns P G H) (x : R P (Γ ++ G) m T) (r : Mark P G H Γ m n) :
    ∃ U, Red T U ∧ R P (Γ ++ G) n U := by
  have a : Mark P G H Γ (m.ren id) n := by rwa [Spines.renId]
  have g := (carry k x (initial (valid x)) a).finish
  rwa [Spines.renId] at g

theorem keepSort (k : Returns P G H) (x : R P (Γ ++ G) m (sort s)) (r : Mark P G H Γ m n) :
    R P (Γ ++ G) n (sort s) := by
  obtain ⟨_, t, y⟩ := preserve k x r
  rwa [t.fromSort] at y

/-- The reduction at the selected position suffices whenever
    each of its permitted instances answers its assignment. -/
theorem markFits (j : Returns P G H) (h : Mark P G H Γ A V)
    (x : D P (Γ ++ G) A (sort s)) : Fits P G Γ A V := by
  refine ⟨.red h.red, ?_⟩
  intro b
  generalize e : V = W at h
  have r : Red V W := by rw [e]; exact .refl
  clear e
  induction b generalizing W s with
  | move u _ i => exact i (transport x u.ordinary) _ (h.move x u) (r.sub _)
  | cut t _ i =>
    obtain ⟨_, k, d⟩ := h.project t x
    exact i (Subject.reduction x t) _ k (r.trans d)
  | test v _ i => exact i _ r (keepSort j v h) x _ h .refl
  | feed u t _ i =>
    obtain ⟨_, l⟩ := domain x
    obtain ⟨_, k⟩ := codomain x
    have w := Has.conv rfl (Subject.sound u) l t
    cases h with
    | pi _ g => exact i _ _ r (instantiate k w) _ (g.inst (.id _) k w) .refl

end FrontierResearch.Frozen
