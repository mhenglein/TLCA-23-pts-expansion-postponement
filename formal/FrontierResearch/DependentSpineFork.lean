import FrontierResearch.DependentSpineStock

namespace FrontierResearch.DependentSpine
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
open Uniqueness (Functional view piParts)
open DependentTransport (Matchable)
open DependentDomain (Fit Firm Apart)
open ClosedReturn (Lost)
open Companion (HasOne)
open Demand (Uses)
open TwinStream (Head)
open HeadFrame (mapHead Ready)
variable {J K M N : Nat → Prop} {w : Bool}

/-- Neither operand is constrained to be normal. -/
structure Site (P : Spec S) where
  ctx : List (Tm S)
  fn : Tm S
  arg : Tm S
  dom : Tm S
  cod : Tm S
  fail : Miss P ctx fn arg dom cod
  cases : Exposure P ctx fn dom cod ∨ (¬ Exposure P ctx fn dom cod ∧ ∃ g b, fn = app g b)

variable {z : Site P}

theorem Site.exposed (z : Site P) (e : Exposure P z.ctx z.fn z.dom z.cod) :
    ∃ D₀ C Y p s, R P z.ctx z.fn (pi D₀ C) ∧ R P z.ctx (pi D₀ C) (sort s) ∧
      Conv (pi z.dom z.cod) (pi D₀ C) ∧ R P z.ctx z.arg Y ∧ R P z.ctx Y (sort p) ∧
      Conv D₀ Y ∧ (¬ Fit P z.ctx z.arg D₀) ∧ Apart P z.ctx z.arg D₀ ∧
      (¬ NF D₀) ∧ (∃ L E, Red D₀ (pi L E)) ∧
      (DependentDomain.Barrier D₀ ∨ DependentDomain.Shortage P z.ctx D₀) ∧
      (∃ t, R P (D₀ :: z.ctx) C (sort t)) ∧ Lost P (Y :: z.ctx) C ∧
      Lost P z.ctx (C.inst z.arg) ∧ ¬ Cofinal P z.ctx (pi D₀ C) := by
  obtain ⟨_, _, _, x, k, d⟩ := e
  obtain ⟨_, _, y, h, u⟩ := z.fail.both.2
  obtain ⟨n, g, v, p, r⟩ := z.fail.incompatible x k d
  exact ⟨_, _, _, _, _, x, d, k, y, u, (piParts k).1.symm.trans h, n, g, v, p, r,
    codomain d, z.fail.generic x k (DependentDomain.exactFit y) h, z.fail.concrete x k,
    z.fail.notCofinal x k⟩

/-- Without any sorted product presentation, even before matching the
    argument, every compatible sorted assignment is an application. -/
theorem Site.hidden (z : Site P) (e : ¬ Exposure P z.ctx z.fn z.dom z.cod)
    (x : R P z.ctx z.fn X) (c : Conv (pi z.dom z.cod) X) (u : R P z.ctx X (sort p)) :
    (∃ g b, z.fn = app g b) ∧ (∃ g b, X = app g b) ∧
    (∃ L C, Head X (pi L C)) ∧ ∀ {L C}, Red X (pi L C) → Lost P z.ctx (pi L C) := by
  obtain ⟨_, k, j⟩ := c.join
  obtain ⟨_, _, rfl, _⟩ := k.pi_inv
  refine ⟨(z.cases.resolve_left e).2, ?_, HeadFrame.readyOf (WeakHead.standard j), ?_⟩
  · cases X with
    | app => exact ⟨_, _, rfl⟩
    | pi => exact (e ⟨_, _, _, x, c, u⟩).elim
    | sort => cases j.fromSort
    | lam => obtain ⟨_, _, b, _⟩ := Root.fromLam j; cases b
    | var =>
      have k := NF.var.frozen j
      cases k
  · intro L C r V h q y
    obtain ⟨_, _, rfl, _⟩ := h.pi_inv
    exact e ⟨_, _, _, .reduce rfl x (r.trans h), c.trans (.red (r.trans h)), y⟩

/-- Select operands and an exposure. No sorting of the exposure or
    even of its domain is required. -/
structure Choice (z : Site P) where
  X : Tm S
  Y : Tm S
  input : Tm S
  result : Tm S
  levelX : S
  levelY : S
  fn : R P z.ctx z.fn X
  arg : R P z.ctx z.arg Y
  sortedX : R P z.ctx X (sort levelX)
  sortedY : R P z.ctx Y (sort levelY)
  product : Conv (pi z.dom z.cod) X
  domain : Conv z.dom Y
  expose : Red X (pi input result)

theorem Site.choose (z : Site P) : ∃ u : Choice z, Head u.X (pi u.input u.result) := by
  obtain ⟨⟨_, _, x, c, t⟩, _, _, y, h, v⟩ := z.fail.both
  obtain ⟨_, k, j⟩ := c.join
  obtain ⟨_, _, rfl, _⟩ := k.pi_inv
  obtain ⟨_, _, d⟩ := HeadFrame.readyOf (WeakHead.standard j)
  exact ⟨⟨_, _, _, _, _, _, x, y, t, v, c, h, d.red⟩, d⟩

theorem Choice.fresh (u : Choice z) :
    (∃ p, D P (u.Y :: z.ctx) u.result (sort p)) ∧ Lost P (u.Y :: z.ctx) u.result :=
  z.fail.fresh (.reduce rfl u.fn u.expose) (u.product.trans (.red u.expose))
    u.arg u.domain u.sortedY


end FrontierResearch.DependentSpine
