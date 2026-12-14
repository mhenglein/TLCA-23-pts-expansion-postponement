import FrontierResearch.PendingDomainCheck

namespace FrontierResearch.PendingDomain
open Tm Regular
open NormalTelescope (Rules seven)
open HeadCall (CanType)
open InteriorSupply (ann Survives stage)
open TwinStream (Head)
open Penultimate (Seed)
open RigidPrefix (Accept Refusal Descent Literal)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e s t : S} {A L V E : Tm S}
  {u v a c d g h m n r w x z : Tm S} {σ : Nat → Tm S} {j l : Nat}

/-- All walks from a failed level-zero domain preserve rejection,
    including walks unrelated to the original comparison path. -/
def Obstruction (P : Spec S) (Γ : List (Tm S)) (A a : Tm S) :=
  ∃ s V, R P Γ A (sort s) ∧ Refusal P 0 Γ A a V ∧
    ∀ m, Walk P 0 A m → R P Γ m (sort s) ∧ ¬ Safe m ∧
      ((∃ n, Walk P 0 m n ∧ R P Γ n (sort s) ∧ Find (Open P) 0 n) ∨ Growing P Γ m s)

theorem obstruction (h : Descent P Γ A a) : Obstruction P Γ A a := by
  obtain ⟨_, u, _⟩ := h
  obtain ⟨_, x⟩ := u.sorted
  refine ⟨_, _, x, u, ?_⟩
  intro m w
  have g : ¬ Accept P 0 m :=
    fun t => u.block (RigidPrefix.Accept.fits (acceptBefore w t) u.path)
  exact ⟨w.sorting x, fun d => g d.accept, by
    by_cases v : Reaches P m (Find (Open P))
    · obtain ⟨_, l, j⟩ := v
      exact .inl ⟨_, l, l.sorting (w.sorting x), j⟩
    exact .inr (grow ⟨g, v⟩ (w.sorting x))⟩

theorem retained (h : Survives P Γ Δ σ E A L c) :
    Obstruction P Γ L (σ Δ.length) :=
  obstruction (RigidPrefix.retained h).1

theorem located (r : Rules P e) (h : Seed P e Z Γ σ) :
    ∃ Δ A Ξ, Z = Δ ++ A :: Ξ ∧ 0 < Δ.length ∧ Ξ ≠ [] ∧ Literal P Γ Δ σ A (seven e) ∧
      Obstruction P Γ (ann Δ σ A) (σ Δ.length) ∧
      let m := stage (Δ ++ [A]) σ (seven e)
      let n := stage Δ σ (seven e)
      Head (app (ThreeInputs.input e Z σ) (PredicateBinder.after e)) m ∧
        WeakHead.Step m n ∧ Head n (seven e) ∧ CanType P Γ m ∧ ¬ CanType P Γ n := by
  obtain ⟨_, _, _, t, u, v, z, d⟩ := RigidPrefix.located r h
  exact ⟨_, _, _, t, u, v, z, obstruction z.2.2, d⟩

end FrontierResearch.PendingDomain
