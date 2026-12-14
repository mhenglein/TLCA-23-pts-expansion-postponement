import FrontierResearch.ClosedReturnCall

namespace FrontierResearch.ClosedReturn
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

open SupplyReturn (Allowed Reaches)

/-- Both directions of the application can be presented as exact
    substitutions under a sorted normal domain. -/
structure Data (P : Spec S) (e : S) (L b a : Tm S) : Prop where
  domain : R P [] L (sort e)
  fn : R P [] (lam L b) (arr L (sort e))
  input : R P [] a L
  left : NF (lam L b)
  right : NF a

theorem Data.parts (h : Data P e L b a) : NF L ∧ NF b ∧ R P [L] b (sort e) := by
  obtain ⟨_, _, k, y, _⟩ := Repair.generation h.fn
  obtain ⟨_, _, eq, _, r⟩ := k.pi_inv
  cases eq
  cases h.left with
  | lam u v => exact ⟨u, v, .reduce rfl y r⟩

theorem Data.invoke (h : Data P e L b a) :
    R P [] (app (lam L b) a) (sort e) := .app (B := sort e) h.fn h.input

theorem Data.arrow (r : Rules P e) (h : Data P e L b a) :
    R P [] (arr L (sort e)) (sort e) :=
  .prod h.domain ((valid h.parts.2.2).sorts r.ax) (r.rule _)

theorem Data.rightNormal (h : Data P e L b a) (u : Allowed a L) :
    Reaches P [] (app (lam L b) a) := by
  obtain ⟨_, r, v, x⟩ := SupplyReturn.normalize h.parts.1 h.domain h.parts.2.2
    h.parts.2.1 h.right h.input (.red .refl) u
  exact ⟨_, _, .trans .beta r, v, x⟩

theorem Data.leftNormal (r : Rules P e) (h : Data P e L b a)
    (u : Allowed (lam L b) (arr L (sort e))) : Reaches P [] (app (lam L b) a) := by
  have y := h.arrow r
  have x : R P [arr L (sort e)] (app (var 0) (sh a)) (sort e) :=
    .app (B := sort e) (.start y) (.wk h.input y)
  have n : NF (app (var 0) (sh a)) := .app .var (h.right.ren _) (by intro _ _ g; cases g)
  obtain ⟨_, t, v, w⟩ := SupplyReturn.normalize (.pi h.parts.1 .sort) y x n h.left h.fn
    (.red .refl) u
  change Red (app (lam L b) ((sh a).inst (lam L b))) _ at t
  rw [inst_ren_succ] at t
  exact ⟨_, _, t, v, w⟩

theorem cofinal (h : Reaches P Γ T) : Cofinal P Γ T := by
  intro V r
  obtain ⟨_, _, p, n, u⟩ := h
  exact ⟨_, _, n.down ((Conv.red r).symm.trans (.red p)), u⟩


end FrontierResearch.ClosedReturn
