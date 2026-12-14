import FrontierResearch.InteriorSupplyFrontier

namespace FrontierResearch.InteriorSupply
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules Tel Supply applyConv prod feed closed closedRen closeProd tail)
open BareResult (Bare)
open Uniqueness (Functional)
open VisibleArgument (Matches AtHead)
open NormalReturn (arr)
open HeadCall (CanType)
open ExtraArgument.Fixed (NF)
open Uniqueness (view piParts)
open FreshApplied (Fresh Chain)
open VisibleArgument (Seen)
open Delay (advance)
open SingleChange (SomeSort)
open ActualIdentity (ident Crossing)
open PredicateBinder (delay)
open TwoActual (sample Input)
open ClosedReturn (Lost)
open MarkedStop (Hide)
open PolyReturn (push pushSub pushSucc pushZero point restore)
open DependentRead (maps Trace Steps Images Output substitute Family Allows Event Pass)
open ResidualCall (Source From Mark Site Returns Failure Block Fits Answer Round Change First Through LateFailures Hit Actual)
open HeadFrame (mass)
open NormalTelescope (abs seven sevenNF closeAbs)
open ActualIdentity (Cut copy applyLast old)
open HeadCall (Recover)
open VisibleArgument (Position Suffix Obstruction)
open NormalTelescope (skip finish Blocks wrap)
open ActualIdentity (body hvar uvar useAt)
open DomainDescent (slot Original Located Split Head Request Good Safe Shut Inverted)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ Ξ₁ Ξ₂ : List (Tm S)} {e p q s t o : S}
  {A B C L X Y T U V W I E F G M N D₀ J K O R₀ : Tm S}
  {p₀ u v a b c d f g h m n r w x y z : Tm S} {args rest : List (Tm S)}
  {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat} {i j k l lo : Nat} {H H₁ H₂ H₃ : Source S} {F₀ G₀ : Tm S → Prop} {K₀ L₀ : Tm S → Tm S}

theorem cross (w : Fresh P e) (z : Tel P Z)
    (x : R P Z (seven e) (sort e)) (d : Blocks P Z Γ σ) (g : 2 ≤ Γ.length)
    (k : Red (old Z (seven e)) X) (v : Crossing P e (prod Z (seven e)) C X V)
    (y : CanType P (Γ ++ [prod Z (seven e), X]) (probe e Z Γ σ))
    (h : ¬ Recover P (Γ ++ [prod Z (seven e), V]) (probe e Z Γ σ)) :
    ∃ Δ A Ξ, Z = Δ ++ A :: Ξ ∧ Frontier P e Γ Δ Ξ σ A X V := by
  obtain ⟨Δ, A, Ξ, rfl, rfl, rfl, l, m⟩ := index w.base z x (sevenNF e) k v.step
  have u := (boundary w.base z x (sevenNF e) d.supply l).mp ⟨_, .refl, y⟩
  have b := SingleChange.lost (fun t => h ((boundary w.base z x (sevenNF e) d.supply m).mpr t))
  have q : NoPrefix P Γ Δ σ (residual Δ σ (seven e)) := permanent w.base z d.supply x b
  obtain ⟨L, c, s, t⟩ := present w z x d.supply q u
  obtain ⟨T, p, a⟩ := position Δ A (seven e) Ξ σ id
  have o := obstruct s
  rw [← a] at o
  obtain ⟨i, f⟩ := VisibleArgument.indices z d g p o
  exact ⟨Δ, A, Ξ, rfl, rfl, rfl, same w z x l v, ⟨_, p, a, i, f⟩,
    u, b, q, ⟨L, c, s, t⟩,
    fun j n => survives (younger d.supply) (d.supply.nf _ (by simp)) j n q,
    bareRetained w z x d.supply q⟩

theorem Frontier.implicated (h : Frontier P e Γ Δ Ξ σ A X V) :
    VisibleArgument.Critical P Γ (Δ ++ A :: Ξ) σ (seven e) id ∨
      ¬ Suffix (feed Δ σ) := by
  by_cases k : Suffix (feed Δ σ)
  · obtain ⟨_, p, eq, _⟩ := h.seen
    obtain ⟨_, _, y, _⟩ := h.present
    refine .inl ⟨_, _, _, _, p, k, ?_, ?_, ?_⟩
    · rw [eq, ← before]; exact h.before
    · rw [← after]; exact h.after
    · rw [eq]; exact obstruct y
  · exact .inr k

end FrontierResearch.InteriorSupply
