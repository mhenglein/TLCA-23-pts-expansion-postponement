import FrontierResearch.RigidPrefixLiteral

namespace FrontierResearch.RigidPrefix
open Tm Regular
open NormalTelescope (Rules Tel Supply feed closed closeAbs seven)
open HeadCall (CanType)
open InteriorSupply (residual stage)
open TwinStream (Head)
open Penultimate (Seed)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e t : S} {A E : Tm S}
  {u b d f g h r x y z : Tm S} {σ : Nat → Tm S} {i : Nat}

theorem spineStep (Δ : List (Tm S)) (σ : Nat → Tm S) (t : WeakHead.Step f g) :
    WeakHead.Step (feed Δ σ f) (feed Δ σ g) := by
  induction Δ generalizing σ with
  | nil => exact t
  | cons _ _ i => exact .left (i _)

theorem advanceStage (Δ : List (Tm S)) (σ : Nat → Tm S) (A E : Tm S) :
    WeakHead.Step (stage (Δ ++ [A]) σ E) (stage Δ σ E) := by
  rw [InteriorSupply.before, InteriorSupply.after]
  exact spineStep _ _ .root

theorem segment (Δ Ξ : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) :
    Head (stage (Δ ++ Ξ) σ E) (stage Δ σ E) := by
  induction Ξ generalizing Δ with
  | nil => rw [List.append_nil]; exact .nil
  | cons A Ξ i =>
    rw [← List.singleton_append, ← List.append_assoc]
    exact (i _).trans (.cons (advanceStage _ _ _ _) .nil)

theorem fromPredicate (r : Rules P e) (h : Seed P e Z Γ σ) :
    Head (app (ThreeInputs.input e Z σ) (PredicateBinder.after e)) (stage Z σ (seven e)) := by
  unfold ThreeInputs.input
  refine (ThreeInputs.plain _ _ _ _).trans (.cons .root ?_)
  rw [ClosedReturn.runInst, stage, closed (closeAbs r h.tel h.sorted (h.tel.valid.sorts r.ax))]
  exact .nil

theorem stageYes (r : Rules P e) (z : Tel P (Δ ++ Ξ)) (d : Supply P (Δ ++ Ξ) Γ σ)
    (x : R P (Δ ++ Ξ) E (sort e)) (y : CanType P Γ (residual Δ σ E)) :
    CanType P Γ (stage Δ σ E) := by
  have g := InteriorSupply.prescribed r z d x
  exact (InteriorSupply.transportFeed (InteriorSupply.younger d)
    (InteriorSupply.youngerMap (d.ordinary z)) g).2 .refl y

theorem typed (r : Rules P e) (h : Seed P e (Δ ++ A :: Ξ) Γ σ)
    (u : Literal P Γ Δ σ A (seven e)) :
    CanType P Γ (stage (Δ ++ [A]) σ (seven e)) ∧ ¬ CanType P Γ (stage Δ σ (seven e)) := by
  obtain ⟨⟨_, y⟩, z, _⟩ := u
  have b : CanType P Γ (residual (Δ ++ [A]) σ (seven e)) := by
    rw [residual, DomainDescent.absOuter, InteriorSupply.older, sub]
    obtain ⟨_, _, g, _⟩ := Pair.appInv y
    exact ⟨_, g⟩
  have e₀ : Δ ++ A :: Ξ = (Δ ++ [A]) ++ Ξ := by simp
  refine ⟨stageYes (Ξ := Ξ) r (e₀ ▸ h.tel) (e₀ ▸ h.blocks.supply) (e₀ ▸ h.sorted) b, ?_⟩
  rw [InteriorSupply.after]
  exact fun x => z (InteriorSupply.remove x)

end FrontierResearch.RigidPrefix
