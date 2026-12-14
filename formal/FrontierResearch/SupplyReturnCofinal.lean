import FrontierResearch.SupplyReturnDevelop

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalReturn (one)
open LambdaInput (Cofinal)

theorem advance (q : Nat) (v : Ordinary i P Γ Δ k σ) (frozen : evolved σ = σ)
    (d : D P Γ m T) :
    Red (Delay.advance q (tr i k σ m)) (tr i k σ (Delay.advance q m)) := by
  induction q generalizing m with
  | zero => exact .refl
  | succ q j =>
    have h := AtCall.all (development i) v d
    rw [frozen] at h
    exact (Budget.mapRed q h).trans (j (Subject.parallel d (Par.id _).triangle))

theorem cover (v : Ordinary i P Γ Δ k σ) (frozen : evolved σ = σ)
    (d : D P Γ m T) (p : Red (m.sub σ) n) :
    ∃ U, Red m U ∧ Red n (tr i k σ U) := by
  obtain ⟨q, y⟩ := Parallel.count p
  exact ⟨_, Budget.later (Nat.zero_le q) m, (Delay.bound y).trans
    ((Budget.mapRed q (start i k σ m)).trans (advance q v frozen d))⟩

theorem CofinalCongr (h : Cofinal P Γ T) (c : Conv T U) : Cofinal P Γ U := by
  obtain ⟨_, r, v⟩ := c.join
  exact (h.red r).back v

/-- Arbitrary order, arbitrary arity, no normalization of the
    codomain or its reducts. The sort reached may vary. -/
theorem cofinal (h : Simple i T) (x : R P Γ a T) (v : NF a)
    (c : Cofinal P Γ (pi T B)) : Cofinal P Γ (B.inst a) := by
  obtain ⟨_, _, r, y⟩ := c .refl
  obtain ⟨_, W, rfl, l, u⟩ := r.pi_inv
  cases h.nf.frozen l
  obtain ⟨_, g⟩ := codomain y
  obtain ⟨_, s⟩ := domain y
  apply LambdaInput.Cofinal.back (T := W.inst a) _ (u.sub (single a))
  intro V d
  have fixed : evolved (single a) = single a := by
    rw [evolvedOne, v.frozen (Par.id _).triangle.red]
  obtain ⟨U, z, p⟩ := cover (oneOrdinary (Subject.sound x) h (.red .refl))
    fixed (Subject.sound g) d
  obtain ⟨_, _, t, k⟩ := c (.pi .refl (u.trans z))
  obtain ⟨_, _, rfl, e, q⟩ := t.pi_inv
  cases h.nf.frozen e
  obtain ⟨_, j⟩ := codomain k
  have t := Action.translate (action i) j (oneEnv x ⟨h, _, s⟩)
  exact ⟨_, _, p.trans (Law.reduce (law i) one (single a) q), t.1⟩

/-- Include the open, untyped shape test and exceptional first
    domain of C087. A supplied assignment need only be convertible. -/
def Safe (a T : Tm S) := NormalReturn.Ready a ∨ NormalReturn.Fits a T ∨ ∃ i, Simple i T

theorem Safe.ren (h : Safe a T) (ρ : Nat → Nat) : Safe (a.ren ρ) (T.ren ρ) := by
  rcases h with x | y | ⟨_, z⟩
  · exact .inl (x.rename _)
  · exact .inr (.inl (y.rename _))
  · exact .inr (.inr ⟨_, z.ren _⟩)

theorem retain (h : Safe a T) (x : R P Γ a T) (v : NF a) (z : Conv T A)
    (c : Cofinal P Γ (pi A B)) : Cofinal P Γ (B.inst a) := by
  rcases h with r | s | ⟨_, w⟩
  · exact NormalReturn.recover x z v (.inl r) c
  · exact NormalReturn.recover x z v (.inr s) c
  · exact cofinal w x v (c.red (.pi (w.nf.down z.symm) .refl))

theorem Simple.raise (h : Simple i X) : Simple (i+1) X := by
  induction h with
  | leaf n p => exact .leaf n p
  | arrow _ _ a b => exact .arrow a b

theorem identity (h : Simple i L) (x : R P Γ (lam L (var 0)) T)
    (c : Cofinal P Γ (pi T B)) : Cofinal P Γ (B.inst (lam L (var 0))) := by
  obtain ⟨_, _, r, y, _⟩ := Repair.generation x
  cases (h.nf.ren Nat.succ).frozen (Pair.varInv y .zero)
  cases (NF.pi h.nf (h.nf.ren Nat.succ)).frozen r
  exact cofinal (.arrow h h.raise) x (.lam h.nf .var) c

end FrontierResearch.SupplyReturn
