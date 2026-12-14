import FrontierResearch.SupplyReturn

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}

theorem Link.sorted (h : Link X T U) (v : Simple i X) (x : R P Γ X (sort s))
    (y : R P Γ T (sort t)) : R P Γ U (sort t) := by
  induction h generalizing Γ t with
  | same => exact y
  | atEnd k c =>
    obtain ⟨_, u⟩ := k.sorted x
    have n := (k.simple v).nf
    exact n.retype u (Subject.reduction (Subject.sound y) (n.down c))
  | cod _ a =>
    obtain ⟨_, _, g, b, rule⟩ := Pair.form y
    exact .prod g (a (v.ren _) (.wk x g) b) rule

theorem Link.apply (h : Link X (pi A B) U) (v : Simple i X) (x : R P Γ f U)
    (g : R P Γ a Y) (c : Conv Y A) :
    ∃ V, Link X (B.inst a) V ∧ R P Γ (app f a) V := by
  cases h with
  | same => exact ⟨_, .same, NormalTelescope.applyConv x g c⟩
  | cod z => exact ⟨_, z.inst a, NormalTelescope.applyConv x g c⟩
  | atEnd k eq =>
    have p := k.simple v
    obtain ⟨D, C, rfl, l, b⟩ := (p.nf.down eq).pi_inv
    cases i with
    | zero => exact (p.base .refl).elim
    | succ i =>
      obtain ⟨_, V, rfl, _⟩ := p.arrowParts
      have u := NormalTelescope.applyConv x g (c.trans (.red l))
      have j := b.sub (single a)
      rw [inst_ren_succ] at u
      rw [← Tm.inst, ← Tm.inst, inst_ren_succ] at j
      exact ⟨_, .atEnd (.next k) (.red j), u⟩

structure Images (P : Spec S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) (X : Tm S) : Prop where
  valid : Valid P .only Δ
  sorted : ∃ s, R P Δ X (sort s)
  vars : ∀ {i T}, Lookup Γ i T → ∃ U, Link X (T.sub σ) U ∧ R P Δ (σ i) U

theorem Images.drop (h : Images P (A :: Γ) Δ σ X) :
    Images P Γ Δ (fun j => σ (j+1)) X where
  valid := h.valid
  sorted := h.sorted
  vars l := by
    have x := h.vars (.succ l)
    rwa [sub_ren] at x

theorem Images.extend (h : Images P Γ Δ σ X) (d : R P Δ (A.sub σ) (sort s)) :
    Images P (A :: Γ) (A.sub σ :: Δ) (lift σ) (sh X) where
  valid := h.valid.extend d
  sorted := by obtain ⟨_, x⟩ := h.sorted; exact ⟨_, .wk x d⟩
  vars l := by
    cases l with
    | zero => rw [sub_ren_succ]; exact ⟨_, .same, .start d⟩
    | succ l =>
      obtain ⟨_, k, x⟩ := h.vars l
      rw [sub_ren_succ]; exact ⟨_, k.up, .wk x d⟩

theorem atSort (c : ∃ U, Link X (sort s) U ∧ R P Γ m U) : R P Γ m (sort s) := by
  obtain ⟨_, h, d⟩ := c
  exact .reduce rfl d (NF.sort.down h.conv.symm)

/-- An arbitrary R derivation. The distinguished target assignment
    can have functional inputs at any finite depth. -/
theorem replace (d : R P Γ m T) (h : Images P Γ Δ σ X) (v : Simple i X) :
    ∃ U, Link X (T.sub σ) U ∧ R P Δ (m.sub σ) U := by
  induction d generalizing Δ σ X with
  | ax a => exact ⟨_, .same, h.valid.sorts a⟩
  | start => exact h.vars .zero
  | wk _ _ j _ => rw [sub_ren, sub_ren]; exact j h.drop v
  | prod _ _ r j k =>
    have a := atSort (j h v)
    exact ⟨_, .same, .prod a (atSort (k (h.extend a) (v.ren _))) r⟩
  | @abs _ A _ B _ _ _ j k =>
    have p : R P Δ (pi (A.sub σ) (B.sub (lift σ))) _ := atSort (k h v)
    obtain ⟨_, _, a, b, rule⟩ := Pair.form p
    obtain ⟨_, l, y⟩ := j (h.extend a) (v.ren _)
    obtain ⟨_, x⟩ := h.sorted
    exact ⟨_, .cod l, .abs y (.prod a (l.sorted (v.ren _) (.wk x a) b) rule)⟩
  | app _ _ j k =>
    obtain ⟨_, l, x⟩ := j h v
    obtain ⟨_, b, y⟩ := k h v
    rw [sub_inst]
    exact Link.apply l v x y b.conv.symm
  | reduce _ _ r j =>
    obtain ⟨_, l, x⟩ := j h v
    obtain ⟨_, c, z⟩ := l.project (r.sub _)
    exact ⟨_, c, .reduce rfl x z⟩
  | conv bad => cases bad

theorem move (v : Simple i X) (x : R P Γ X (sort s)) (c : Conv A X)
    (d : R P (A :: Γ) m T) :
    ∃ U, Link (sh X) T U ∧ R P (X :: Γ) m U := by
  have h : Images P (A :: Γ) (X :: Γ) var (sh X) := by
    refine ⟨(valid x).extend x, ⟨_, .wk x x⟩, ?_⟩
    intro j T g
    rw [sub_id]
    cases g with
    | zero => exact ⟨_, .atEnd .self (Spines.convRen c _), .start x⟩
    | succ l => exact ⟨_, .same, .wk ((valid x).vars l) x⟩
  have y := replace d h (v.ren _)
  rwa [sub_id, sub_id] at y

end FrontierResearch.SupplyReturn
