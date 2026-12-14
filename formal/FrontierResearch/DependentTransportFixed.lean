import FrontierResearch.DependentTransportFirst

namespace FrontierResearch.DependentTransport
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open SupplyReturn (layer layerDev layerPlug layerMono Reaches Allowed)

open SortArgument (five)
open NormalTelescope (seven sevenNF fiveFixed sevenFixed)
open HeadCall (CanType)
variable {W : Tm S}


/-- A sufficient check on argument positions only, without typing data. -/
def Gentle (σ : Nat → Tm S) : Tm S → Prop
  | sort _ | var _ => True
  | pi A b | lam A b => Gentle σ A ∧ Gentle (lift σ) b
  | app f a => Gentle σ f ∧ Gentle σ a ∧
      ∀ {v}, Red (a.sub σ) v → NF v → NormalReturn.Ready v

theorem Gentle.clear (g : Gentle σ m) : ¬ Hit P Γ σ m := by
  intro t
  induction t with
  | root _ r y u => exact u (y.allowed ⟨_, .red .refl, .inl (g.2.2 r y.arg)⟩)
  | left _ j => exact j g.1
  | right _ j => exact j g.2.1
  | annotation q _ j => rcases q with rfl | rfl <;> exact j g.1
  | body q _ _ _ _ j => rcases q with rfl | rfl <;> exact j g.2

theorem gentleFive (i : Nat) : Gentle σ (lam (sort e) (app (var i) (sort e))) := by
  refine ⟨trivial, trivial, trivial, ?_⟩
  intro v r _
  cases r.fromSort
  exact .stop (by intro _ _ p; cases p)

theorem noSeven (d : Blocks P Z (V :: W :: Γ) σ) (e : S) :
    ¬ Hit P (V :: W :: Γ) σ (seven e) := by
  apply Gentle.clear
  refine ⟨trivial, gentleFive _, ?_⟩
  intro v r _
  have y := (Tm.app.inj (sevenFixed (e := e) d)).2
  change (sh (five e)).sub σ = sh (five e) at y
  rw [y] at r
  have n : NF (sh (five e)) := .lam .sort (.app .var .sort (by intro _ _ p; cases p))
  cases n.frozen r
  change NormalReturn.Ready (lam (sort e) (app (var 2) (sort e)))
  exact NormalReturn.unary .sort (by simp [Demand.Uses]) (by intro _ _ p; cases p)
    (by intro p; cases p)

theorem fiveComplete (z : Tel P Z) (d : Blocks P Z (W :: Γ) σ)
    (w : Complete P Z (W :: Γ) σ) (x : CanType P Z (five e)) :
    CanType P (W :: Γ) (five e) := by
  obtain ⟨_, y⟩ := x
  obtain ⟨_, _, r, _, _, _, b, _⟩ :=
    normalize (Subject.sound y) ⟨d.supply, w, d.supply.ordinary z⟩ (gentleFive _).clear
  rw [fiveFixed d] at r
  have n : NF (five e) := .lam .sort (.app .var .sort (by intro _ _ p; cases p))
  cases n.frozen r
  exact ⟨_, b⟩

theorem sevenComplete (z : Tel P Z) (d : Blocks P Z (V :: W :: Γ) σ)
    (w : Complete P Z (V :: W :: Γ) σ) (x : R P Z (seven e) (sort e)) :
    R P (V :: W :: Γ) (seven e) (sort e) := by
  obtain ⟨_, r, _, b⟩ :=
    (normalize (Subject.sound x) ⟨d.supply, w, d.supply.ordinary z⟩ (noSeven d e)).sorted
  rw [sevenFixed d] at r
  cases (sevenNF e).frozen r
  exact b

end FrontierResearch.DependentTransport
