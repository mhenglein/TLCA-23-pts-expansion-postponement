import FrontierResearch.SingleChangeRestrictions

namespace FrontierResearch.SingleChange
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open LambdaInput (Cofinal)
open NormalTelescope (prod feed skip dummy system)
open NormalReturn (arr)
open SupplyReturn (Raised Suffix Right layer LayerMap)
open SortWitness (NoPi NoSort)
variable {F G : Tm S → Prop} {o h : Nat}
open NormalTelescope (seven sevenNF sevenFixed ClosedSpecializes)
open ClosedReturn (Lost appendLast)
open DependentDomain (Fit Apart)
variable {lo n : Nat} {W G₀ K D₀ Q : Tm S}

/-- A closed normal argument reaches the bad part of the chain.
    Keep the normal introduction itself, with its own sorted product. -/
def LambdaDrop (P : Spec S) (Y B : Tm S) :=
  ∃ L b U, Y = pi L U ∧ NF (lam L b) ∧ R P [L] b U ∧ Lost P [] (B.inst (lam L b))

/-- At an open boundary the next declaration is supplied unchanged
    as a variable. At a closed one the next image is a normal lambda. -/
def AtBoundary (P : Spec S) (e : S) (N : Nat) :=
  ∃ (Z Γ : List (Tm S)) (σ : Nat → Tm S) (A E Y : Tm S) (n : Nat),
    Tel P (A :: Z) ∧ Blocks P Z Γ σ ∧
    R P (A :: Z) E (sort e) ∧ NF E ∧ Ends e n E ∧
    0 < n ∧ (∃ t, R P Γ Y (sort t)) ∧ Conv Y (A.sub σ) ∧
    SomeSort P Γ ((pi A E).sub σ) ∧
    let B := E.sub (lift σ)
    Lost P (Y :: Γ) B ∧
    (Γ.length + 1 + n = N ∨
     (Γ = [] ∧ N ≤ n ∧ LambdaDrop P Y B))

theorem lostRed (h : Lost P Γ T) (r : Red T U) : Lost P Γ U :=
  fun v => h (r.trans v)

theorem lambdaLost (h : LambdaDrop P Y B) (u : ∃ t, R P [] Y (sort t)) :
    Lost P [Y] B := by
  obtain ⟨_, _, _, rfl, _, x, g⟩ := h
  obtain ⟨_, v⟩ := u
  intro V r q y
  exact g (r.sub _) q (instantiate y (.abs x v))

theorem closedDrop (d : Supply P (A :: Z) [] σ)
    (v : SomeSort P [] ((pi A E).sub (tail σ)))
    (h : Lost P [] (E.sub σ)) :
    ∃ Y, (∃ t, R P [] Y (sort t)) ∧ Conv Y (A.sub (tail σ)) ∧
      LambdaDrop P Y (E.sub (lift (tail σ))) := by
  obtain ⟨_, _, r, u⟩ := v
  obtain ⟨_, _, rfl, l, k⟩ := r.pi_inv
  obtain ⟨_, g⟩ := codomain u
  obtain ⟨_, y, c⟩ := d.get .zero
  rw [sub_ren] at c
  have bad : Lost P [] ((E.sub (lift (tail σ))).inst (σ 0)) := by
    rw [NormalTelescope.finish]
    exact h
  have n := d.nf 0 (by simp)
  by_cases t : ∃ L b, σ 0 = lam L b
  · obtain ⟨_, _, e⟩ := t
    rw [e] at y n bad
    obtain ⟨_, _, p, q, z⟩ := Repair.generation y
    exact ⟨_, ⟨_, z⟩, (Conv.red p).trans c, _, _, _, rfl, n, q, bad⟩
  · obtain ⟨_, x⟩ := DependentDomain.closedValue n (fun e => t ⟨_, _, e⟩) y
    obtain ⟨_, m, j⟩ := DependentDomain.literalFit (.reduce rfl y x)
      ((Conv.red x).symm.trans (c.trans (.red l)))
    obtain ⟨_, z, b⟩ :=
      (DependentDomain.replace (DependentDomain.range _ _) m j g).finish
    rw [z.fromSort] at b
    exact (bad (k.sub _) _ b).elim


end FrontierResearch.SingleChange
