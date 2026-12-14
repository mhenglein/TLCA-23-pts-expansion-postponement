import FrontierResearch.DependentSpineInfer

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

/-- A first product required outside the input term. No change to
    the input context, even for a declaration in an old prefix. -/
def Outside (P : Spec S) (Γ : List (Tm S)) :=
  ∃ i T X Y, Lookup Γ i T ∧ Head T (pi X Y) ∧ Trouble P Γ (pi X Y)

theorem olderRecord (d : D P Γ m T) (o : RequestSupport.Old i m) :
    ∃ J, Record m J ∧ ∀ j, J j → i ≤ j := by
  let ρ := fun k => max i k
  have u : m.ren ρ = m := (o (τ := id) (fun j h => Nat.max_eq_right h)).trans (Spines.renId _)
  obtain ⟨_, y⟩ := trace d
  obtain ⟨_, x, g⟩ := y.ren ρ
  rw [u] at x
  refine ⟨_, x, ?_⟩
  intro j l
  obtain ⟨_, rfl, _⟩ := g _ l
  exact Nat.le_max_left _ _

theorem stockAt (v : Valid P .only Γ) (n : ¬ Outside P Γ)
    (l : Lookup Γ i T) (h : Head T (pi X Y)) :
    ∃ s, R P Γ (pi X Y) (sort s) := by
  suffices a : ∀ k i T X Y, Γ.length ≤ i+k → Lookup Γ i T → Head T (pi X Y) →
      ∃ s, R P Γ (pi X Y) (sort s) from a Γ.length i T X Y (by omega) l h
  intro k
  induction k with
  | zero =>
    intro i T X Y b u _
    have j := (RequestSupport.lookup u (Nat.le_refl _)).1
    omega
  | succ k ih =>
    intro i T X Y b u p
    obtain ⟨_, y⟩ := FailedReturn.assigned v u
    have d := Subject.reduction (Subject.sound y) p.red
    obtain ⟨J, g, t⟩ := olderRecord d
      ((RequestSupport.lookup u (Nat.le_refl _)).2.red p.red)
    have z : Stock P Γ J := by
      intro j U a m
      have r := t _ m
      obtain ⟨_, _, f⟩ := g.ready d a m
      obtain ⟨_, e⟩ := ih _ _ _ _ (by omega) a f
      exact ⟨_, _, _, f, e⟩
    exact ⟨_, atSort (g.infer d v z (fun r => n ⟨_, _, _, _, u, p, r⟩))⟩

theorem inspect (v : Valid P .only Γ) (d : D P Γ m T) (b : ¬ HasOne P Γ m T) :
    Trouble P Γ m ∨ Outside P Γ := by
  apply Classical.or_iff_not_imp_right.mpr
  intro n
  apply Classical.byContradiction
  intro u
  obtain ⟨J, g⟩ := trace d
  apply b
  refine g.infer d v ?_ u
  intro i X l k
  obtain ⟨_, _, p⟩ := g.ready d l k
  obtain ⟨_, y⟩ := stockAt v n l p
  exact ⟨_, _, _, p, y⟩

theorem inspectSort (v : Valid P .only Γ) (d : D P Γ m (sort s))
    (b : ¬ R P Γ m (sort s)) : Trouble P Γ m ∨ Outside P Γ :=
  inspect v d (fun y => b (atSort y))

theorem closed (d : D P [] m (sort s)) (b : ¬ R P [] m (sort s)) : Trouble P [] m := by
  rcases inspectSort ⟨fun h => .ax h, fun l => by cases l⟩ d b with y|⟨_, _, _, _, l, _⟩
  · exact y
  · cases l


end FrontierResearch.DependentSpine
