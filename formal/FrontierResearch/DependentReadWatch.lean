import FrontierResearch.DependentReadMap

namespace FrontierResearch.DependentRead
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules Tel applyConv)
open NormalReturn (arr)
open HeadCall (CanType)
open ExtraArgument.Fixed (NF)
open Uniqueness (view piParts)
open FreshApplied (Fresh)
open VisibleArgument (Seen)
open MarkedStop (Hide)
open PolyReturn (push pushSub pushSucc pushZero point restore)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p q s t o : S}
  {A B C L X Y T U V W I E F G M N D₀ J K O R₀ : Tm S}
  {p₀ u v a b c d f g h m n r w x y z : Tm S} {args rest : List (Tm S)}
  {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat} {i j k l lo : Nat}
  {path : Address} {μ ν : Nat → Option Address}

def Watch (μ : Nat → Option Address) (T : Tm S) (σ : Nat → Tm S) :=
  ∀ {i p}, μ i = some p → ∃ G, Follows p G ∧ T = G.inst (σ i)

theorem Watch.read (v : Watch μ T σ) (x : R P Γ T U) : Reads μ P Γ σ := by
  intro i p h
  obtain ⟨_, y, rfl⟩ := v h
  exact y.read x

theorem Watch.move (v : Watch μ T σ) (δ : Nat → Tm S) :
    Watch μ (T.sub δ) (fun i => (σ i).sub δ) := by
  intro i p h
  obtain ⟨_, y, rfl⟩ := v h
  exact ⟨_, y.map δ, sub_inst _ _ _⟩

theorem Watch.red (v : Watch μ T σ) (r : Red T U) :
    ∃ τ, (∀ i, Red (σ i) (τ i)) ∧ Watch μ U τ := by
  have pick (i : Nat) : ∃ b, Red (σ i) b ∧
      ∀ {p}, μ i = some p → ∃ G, Follows p G ∧ U = G.inst b := by
    cases g : μ i with
    | none => exact ⟨_, .refl, fun k => by cases k⟩
    | some p =>
      obtain ⟨_, y, rfl⟩ := v g
      obtain ⟨_, _, x, u, h⟩ := project y r
      exact ⟨_, x, fun k => by cases k; exact ⟨_, u, h⟩⟩
  exact ⟨fun i => Classical.choose (pick i), fun i => (Classical.choose_spec (pick i)).1,
    fun {i p} g => (Classical.choose_spec (pick i)).2 g⟩

theorem Watch.next (v : Watch μ (pi A B) σ) (h : Conv B (Y.sub (lift σ)))
    (a : Tm S) (x : ∀ {p}, ν 0 = some p → Tip p 0 Y)
    (y : ∀ {i p}, ν (i+1) = some p → μ i = some (.down p)) :
    Watch ν (B.inst a) (push σ a) := by
  intro i p g
  cases i with
  | zero =>
    have d : Follows p (Y.sub (lift σ)) := ⟨_, .refl, (x g).sub rfl⟩
    exact ⟨_, d.conv h.symm, rfl⟩
  | succ i =>
    obtain ⟨_, w, l⟩ := v (y g)
    rw [pushSucc]
    exact w.next l.symm a

end FrontierResearch.DependentRead
