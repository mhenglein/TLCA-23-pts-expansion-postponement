import FrontierResearch.Pair

namespace FrontierResearch.Descent
open Tm Regular Delay

abbrev Term := Tm Unit

/-- Read just one branch. At a product follow the codomain, at an
    application its argument. At a lambda count the move into its
    introduction product. We even allow an unrelated older context. -/
inductive Trace : Nat → Term → Prop
  | var {i} : Trace 0 (.var i)
  | star : Trace 0 Delay.star
  | pi {k A B} : Trace k B → Trace k (.pi A B)
  | app {k a f} : Trace k a → Trace k (.app f a)
  | lam {k Γ A b B} : R P (A :: Γ) b B → Trace k (.pi A B) → Trace (k+1) (.lam A b)

variable {W A B T m b a n f : Term} {Γ Δ : List Term} {j k : Nat}
private def Walk (Γ : List Term) (m : Term) :=
  ∃ k, ∀ {Δ} {ρ : Nat → Nat}, MapTo P .only Γ Δ (fun i => var (ρ i)) → Trace k (m.ren ρ)

private theorem along {ρ : Nat → Nat} (h : R P Γ m T)
    (w : MapTo P .only Γ Δ (fun i => var (ρ i))) : R P Δ (m.ren ρ) (T.ren ρ) := by
  rw [ren_as_sub, ren_as_sub]; exact transport h w

private theorem up {ρ : Nat → Nat} (w : MapTo P .only Γ Δ (fun i => var (ρ i)))
    (a₀ : R P Γ A star) :
    MapTo P .only (A :: Γ) (A.ren ρ :: Δ) (fun i => var (under ρ i)) := by
  rw [ren_as_sub]
  have e : (fun i => var (under ρ i) : Nat → Term) = lift (fun i => var (ρ i)) := by
    funext i; cases i <;> rfl
  rw [e]
  exact extend w (transport a₀ w)

private theorem walk (h : R P Γ m T) : Walk Γ m := by
  induction h with
  | ax => exact ⟨0, fun _ => .star⟩
  | start => exact ⟨0, fun _ => .var⟩
  | wk _ _ i _ =>
    obtain ⟨k, g⟩ := i
    refine ⟨k, ?_⟩
    intro Δ ρ w
    rw [ren_ren]
    exact g (tail w)
  | prod d _ _ _ i =>
    obtain ⟨k, g⟩ := i
    exact ⟨k, fun w => .pi (g (up w d))⟩
  | abs d form _ i =>
    obtain ⟨_, v⟩ := domain form
    obtain ⟨k, g⟩ := i
    exact ⟨k+1, fun w => .lam (along d (up w v)) (g w)⟩
  | app _ _ _ i =>
    obtain ⟨k, g⟩ := i
    exact ⟨k, fun w => .app (g w)⟩
  | conv bad => cases bad
  | reduce _ _ _ i => exact i

theorem trace (h : R P Γ m T) : ∃ k, Trace k m := by
  obtain ⟨k, g⟩ := walk h
  have w : MapTo P .only Γ Γ (fun i => var (id i)) := by
    refine ⟨valid h, ?_⟩
    intro i X d
    rw [show (fun i => var (id i) : Nat → Term) = var from rfl, sub_id]
    exact (valid h).vars d
  exact ⟨k, by simpa only [Spines.renId] using g w⟩

/-- Lower bound on *every* codomain of *every* product reduct, even
    after substitution, instantiation and arbitrary further reduction. -/
def Deep (k : Nat) (W : Term) : Prop :=
  ∀ ⦃σ A B a C j⦄, Red (W.sub σ) (pi A B) → Red (B.inst a) C → Trace j C → k ≤ j

theorem Deep.sub (h : Deep k W) (σ : Nat → Term) : Deep k (W.sub σ) := by
  intro τ X Y a C j d r t
  rw [sub_sub] at d
  exact h d r t

theorem Deep.ren (h : Deep k W) (ρ : Nat → Nat) : Deep k (W.ren ρ) := by
  rw [ren_as_sub]; exact h.sub _

theorem Deep.red (h : Deep k W) (d : Red W T) : Deep k T :=
  fun {_ _ _ _ _ _} g => h ((d.sub _).trans g)

theorem Deep.bound (h : Deep k W) (p : Red W (pi A B)) (r : Red (B.inst a) T)
    (t : Trace j T) : k ≤ j := by
  refine h (σ := var) (A := A) ?_ r t
  rwa [sub_id]

theorem Deep.variable {i} (h : Deep k W) (l : Lookup Γ i W)
    (y : R P Γ (app (var i) a) T) (t : Trace j T) : k ≤ j := by
  obtain ⟨_, _, g, _, d⟩ := Pair.appInv y
  exact h.bound (Pair.varInv g l) d t

/-- The same W must carry every lower bound. The concrete product
    and the R sorting exclude vacuous examples. -/
theorem obstruction (w : R P [] W star) (p : Red W (pi star B))
    (all : ∀ k, Deep k W) : ¬ EP P := by
  intro ep
  have u : R P [] star star := .ax trivial
  have v := Has.wk w u
  let Δ := [W.ren Nat.succ, star]
  have l : Lookup Δ 0 ((W.ren Nat.succ).ren Nat.succ) := .zero
  have f : R P Δ (var 0) ((W.ren Nat.succ).ren Nat.succ) := .start v
  have x : R P Δ (var 1) star := .wk (.start u) v
  have h := Has.app (.reduce rfl f ((p.ren Nat.succ).ren Nat.succ)) x
  obtain ⟨_, _, y, z⟩ := Pair.necessary ep w u h
  obtain ⟨j, t⟩ := trace z
  exact Nat.not_succ_le_self j ((((all (j+1)).ren Nat.succ).ren Nat.succ).variable l y t)

end FrontierResearch.Descent
