import FrontierResearch.DependentDomainFirm

namespace FrontierResearch.DependentDomain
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

open Spines (Stuck)

def Rigid (F : Tm S → Prop) :=
  ∀ {X}, F X → Stuck X

theorem Rigid.up (h : Rigid F) : Rigid (Raised F) := by
  rintro _ ⟨X, v, rfl⟩ A b r
  have z := r.ren Nat.pred
  rw [Thin.lower] at z
  exact h v z

theorem noLambda (v : Stuck U) (c : Conv (lam A b) U) : False := by
  obtain ⟨_, l, k⟩ := c.join
  obtain ⟨_, _, rfl, _⟩ := Root.fromLam l
  exact v k

theorem Patch.cross (u : Patch F T U) (v : Rigid F) (r : Par T X) :
    ∃ Y, Patch F X Y ∧ Red U Y := by
  induction u generalizing X with
  | var => cases r; exact ⟨_, .var, .refl⟩
  | sort => cases r; exact ⟨_, .sort, .refl⟩
  | stop g c => exact ⟨_, .stop g ((Conv.red r.red).symm.trans c), .refl⟩
  | literal x =>
    exact ⟨_, .literal (NF.sort.down ((Conv.red r.red).symm.trans (.red x))), .refl⟩
  | pi _ _ i j =>
    cases r with
    | pi l k =>
      obtain ⟨_, z, p⟩ := i v l
      obtain ⟨_, y, q⟩ := j (Rigid.up v) k
      exact ⟨_, .pi z y, .pi p q⟩
  | lam _ _ i j =>
    cases r with
    | lam l k =>
      obtain ⟨_, z, p⟩ := i v l
      obtain ⟨_, y, q⟩ := j (Rigid.up v) k
      exact ⟨_, .lam z y, .lam p q⟩
  | app _ _ i j =>
    cases r with
    | app l k =>
      obtain ⟨_, z, p⟩ := i v l
      obtain ⟨_, y, q⟩ := j v k
      exact ⟨_, .app z y, .app p q⟩
    | beta l k =>
      obtain ⟨_, z, p⟩ := i v (.lam (.id _) l)
      obtain ⟨_, y, q⟩ := j v k
      cases z with
      | lam _ u => exact ⟨_, u.plug y, (Red.app p q).trans .beta⟩
      | literal t => obtain ⟨_, _, e, _⟩ := Root.fromLam t; cases e
      | stop g c => exact (noLambda (v g) c).elim

theorem Patch.project (u : Patch F T U) (v : Rigid F) (r : Red T X) :
    ∃ Y, Patch F X Y ∧ Red U Y := by
  apply r.preserve (Q := fun z => ∃ y, Patch F z y ∧ Red U y) _ ⟨_, u, .refl⟩
  rintro _ _ ⟨_, g, d⟩ p
  obtain ⟨_, c, e⟩ := g.cross v p
  exact ⟨_, c, d.trans e⟩


end FrontierResearch.DependentDomain
