import FrontierResearch.RigidPrefixRoute

namespace FrontierResearch.RigidPrefix
open Tm Regular
open NormalTelescope (Rules feed seven)
open HeadCall (CanType)
open InteriorSupply (stage)
open TwinStream (Head)
open Penultimate (Seed)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e s t : S} {A B X Y T U V : Tm S}
  {u v a c d g h m n r x y z : Tm S} {σ : Nat → Tm S} {i j k l : Nat}

/-- In the displayed realization of the normal predicate test,
    the immediate loss occurs with unchanged younger arguments. -/
theorem located (r : Rules P e) (h : Seed P e Z Γ σ) :
    ∃ Δ A Ξ, Z = Δ ++ A :: Ξ ∧ 0 < Δ.length ∧ Ξ ≠ [] ∧ Literal P Γ Δ σ A (seven e) ∧
      let m := stage (Δ ++ [A]) σ (seven e)
      let n := stage Δ σ (seven e)
      Head (app (ThreeInputs.input e Z σ) (PredicateBinder.after e)) m ∧
        WeakHead.Step m n ∧ Head n (seven e) ∧ CanType P Γ m ∧ ¬ CanType P Γ n := by
  obtain ⟨Δ, A, Ξ, rfl, u⟩ := select r h
  have g := fromPredicate r h
  refine ⟨_, _, _, rfl, positive u (h.blocks.fixed h.length), older u h.tel, u,
    g.trans ?_, advanceStage Δ σ A _, ?_, typed r h u⟩
  · rw [← List.singleton_append, ← List.append_assoc]
    exact segment _ _ _ _
  · have j := segment [] Δ σ (seven e)
    change Head (stage Δ σ (seven e)) ((seven e).sub σ) at j
    rwa [h.same] at j

/-- The raw substitutions in a comparison cause no issue under EP.
    A sort request has a literal R typing in the chosen context. -/
theorem complete (v : EP P) (c : Conv A V) : Fits P k A V := by
  have j : Closed P (fun _ X Y => Conv X Y) := {
    conv := id
    move u _ := convSub u _
    cut u r := (Conv.red r).symm.trans u
    test := by
      intro Γ k T U s g x
      obtain ⟨_, l, t⟩ := g.join
      have y := Subject.reduction (Subject.sound x) l
      exact ⟨_, t, Repair.exactSort (Repair.drop (v _ _ _ y)), .red l⟩
    feed := by
      intro k X B U g a
      obtain ⟨_, l, t⟩ := g.join
      obtain ⟨_, _, rfl, _, z⟩ := l.pi_inv
      exact ⟨_, _, t, .red (z.sub (single a))⟩
  }
  exact j.fits c

theorem possible (h : Refusal P k Γ A a V) : ¬ EP P :=
  fun ep => h.block (complete ep (.red h.path))

theorem normalCall (h : Seed P e Z Γ σ)
    (d : ∀ {i A}, Lookup Z i A → Prepared P 0 (A.sub σ)) : False := by
  obtain ⟨_, _, y⟩ := all h.blocks.supply d h.sorted
  rw [h.same] at y
  exact h.lost ⟨_, y⟩

end FrontierResearch.RigidPrefix
