import FrontierResearch.SupplyReturnTelescope

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open LambdaInput (Cofinal)
open NormalTelescope (Rules Tel Blocks)

open HeadCall (CanType)
open SortArgument (five)
open NormalTelescope (seven)

theorem withLocals (d : Blocks P Z Γ σ) (h : Before Γ.length Z σ) : Before 0 Z σ := by
  intro j U g _
  rcases Nat.lt_or_ge j Γ.length with l | l
  · rw [d.fixed l]
    exact .nonLam (by intro _ _ eq; cases eq) _
  · exact h g l

theorem cofinalCall (h : Cofinal P Γ (pi A B)) (x : R P Γ f T)
    (c : Conv T (pi A B)) (y : R P Γ a U) (g : Conv U A) :
    ∃ V p, R P Γ (app f a) V ∧ R P Γ V (sort p) := by
  obtain ⟨_, l, r⟩ := c.join
  obtain ⟨_, _, rfl, w, _⟩ := r.pi_inv
  obtain ⟨_, m, k⟩ := (g.trans (.red w)).join
  obtain ⟨_, _, z, u⟩ := h (r.trans (.pi k .refl))
  obtain ⟨_, _, rfl, v, _⟩ := z.pi_inv
  obtain ⟨_, b⟩ := codomain u
  have j := Has.reduce rfl y (m.trans v)
  exact ⟨_, _, .app (.reduce rfl x ((l.trans (.pi k .refl)).trans z)) j, instantiate b j⟩

/-- Work in the whole source context, including g. Its declaration
    is normal there. The target declaration need not be normal. -/
theorem fixedFive (r : Rules P e) {W : Tm S} (z : Tel P Z)
    (d : Blocks P Z (W :: Γ) σ) (h : Before (W :: Γ).length Z σ)
    (x : CanType P Z (five e)) : CanType P (W :: Γ) (five e) := by
  obtain ⟨_, _, _, p, y, _⟩ := ContextForce.sortedBody
    (m := SortArgument.call e) r.ax ⟨_, .refl, x⟩
  obtain ⟨_, rfl, u⟩ := ContextForce.spine p
  cases u.fromSort
  obtain ⟨A, B, f, a, _⟩ := Pair.appInv y
  cases Uniqueness.view (Subject.sound f) with
  | varAt l _ =>
    have t := z.normalLookup l
    cases t.frozen (Pair.varInv f l)
    obtain ⟨_, j⟩ := FailedReturn.assigned z.valid l
    have c := instanceCofinal r z j t d.supply (withLocals d h)
    obtain ⟨_, g, v⟩ := d.supply.get l
    rw [d.fixed (Nat.zero_lt_succ _)] at g
    cases Uniqueness.view (Subject.sound a) with
    | ax ax eq =>
      have k := d.supply.valid.sorts ax
      obtain ⟨_, _, m, w⟩ := cofinalCall c g v k (convSub eq σ)
      exact ⟨_, .abs (.wk m (d.supply.valid.sorts r.ax)) (NormalTelescope.dummySort r w)⟩

theorem fixedSeven (r : Rules P e) {W : Tm S} (z : Tel P Z)
    (d : Blocks P Z (V :: W :: Γ) σ) (h : Before (V :: W :: Γ).length Z σ)
    (x : R P Z (seven e) (sort e)) : R P (V :: W :: Γ) (seven e) (sort e) := by
  have q := instanceCofinal r z x (NormalTelescope.sevenNF e) d.supply (withLocals d h)
  have y : D P _ ((seven e).sub σ) (sort e) :=
    transport (Subject.sound x) (d.supply.ordinary z)
  rw [NormalTelescope.sevenFixed d] at q y
  obtain ⟨_, _, a, b⟩ := q .refl
  cases (NormalTelescope.sevenNF e).frozen a
  exact (NormalTelescope.sevenNF e).retype b y

end FrontierResearch.SupplyReturn
