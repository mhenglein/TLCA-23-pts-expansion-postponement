import FrontierResearch.InteriorSupplyBare

namespace FrontierResearch.InteriorSupply
open Tm Regular
open NormalTelescope (Tel Supply feed seven)
open HeadCall (CanType)
open FreshApplied (Fresh)
open SingleChange (SomeSort)
open ClosedReturn (Lost)
open VisibleArgument (Position)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)} {e : S} {A L X T V E : Tm S}
  {a c d g h m n w x y z : Tm S} {σ : Nat → Tm S} {j k : Nat}

/-- Across exactly this step every typing disappears forever, even
    before application to any younger argument. On the earlier side
    an R-typed reduct exists. All such reducts retain this redex. -/
structure Frontier (P : Spec S) (e : S) (Γ Δ Ξ : List (Tm S)) (σ : Nat → Tm S)
    (A X V : Tm S) : Prop where
  prior : X = side (Δ ++ A :: Ξ) (seven e) (stage (Δ ++ [A]) var (seven e))
  later : V = side (Δ ++ A :: Ξ) (seven e) (stage Δ var (seven e))
  origin : Same P e Δ Ξ A (seven e) X V
  seen : ∃ T, Position (Δ ++ A :: Ξ) σ (seven e) id Δ.length T
    (inner Δ σ (seven e)) (feed Δ σ) ∧ T.sub σ = ann Δ σ A ∧ 0 < Δ.length ∧
    ∃ j L m, Δ.length < j ∧ Γ.length ≤ j ∧ j < (Δ ++ A :: Ξ).length ∧
      Demand.Uses j T ∧ σ j = lam L m
  before : SomeSort P Γ (stage (Δ ++ [A]) σ (seven e))
  after : Lost P Γ (stage Δ σ (seven e))
  permanent : NoPrefix P Γ Δ σ (residual Δ σ (seven e))
  present : ∃ L c, Survives P Γ Δ σ (seven e) A L c ∧
    R P Γ (feed Δ σ (redex L c (σ Δ.length))) (sort e)
  all : ∀ {n}, Red (stage (Δ ++ [A]) σ (seven e)) n → CanType P Γ n →
    ∃ L c, n = feed Δ σ (redex L c (σ Δ.length)) ∧ Survives P Γ Δ σ (seven e) A L c
  bare : ∀ {n}, Red (redex (ann Δ σ A) (inner Δ σ (seven e)) (σ Δ.length)) n →
    CanType P Γ n → ∃ L c, n = redex L c (σ Δ.length) ∧ Survives P Γ Δ σ (seven e) A L c ∧
      R P Γ (feed Δ σ n) (sort e)

theorem present (w : Fresh P e) (z : Tel P (Δ ++ A :: Ξ))
    (x : R P (Δ ++ A :: Ξ) E (sort e)) (d : Supply P (Δ ++ A :: Ξ) Γ σ)
    (h : NoPrefix P Γ Δ σ (residual Δ σ E))
    (y : SomeSort P Γ (stage (Δ ++ [A]) σ E)) :
    ∃ L c, Survives P Γ Δ σ E A L c ∧ R P Γ (feed Δ σ (redex L c (σ Δ.length))) (sort e) := by
  obtain ⟨_, _, k, g⟩ := y
  obtain ⟨L, c, rfl, j⟩ := survives (younger d) (d.nf _ (by simp)) k ⟨_, g⟩ h
  have a := (transportFeed (younger d) (youngerMap (d.ordinary z)) (pending w.base z x d)).1
  rw [before] at k
  exact ⟨L, c, j, sortAt w (Subject.reduction a k) ⟨_, g⟩⟩

end FrontierResearch.InteriorSupply
