import FrontierResearch.VariableArgumentTest
import FrontierResearch.VariableArgumentBoundary
import FrontierResearch.ExtraArgument.Fixed.Normal

namespace FrontierResearch.StationaryArgument
open Tm DelayedTree ExtraArgument.Fixed BareResult
universe u
variable {S : Type u} {σ τ : Nat → Tm S} {a b m T U : Tm S} {k l : Nat}

structure Inert (a : Tm S) : Prop where
  fixed : ∀ {b}, Red a b → b = a
  head : NonLam a

theorem ofNormal (h : NF a) (g : NonLam a) : Inert a := ⟨h.frozen,g⟩

theorem variableImage (i : Nat) : Inert (var (S := S) i) :=
  ofNormal .var (by intro _ _ q; cases q)

theorem sortImage (e : S) : Inert (sort e) :=
  ofNormal .sort (by intro _ _ q; cases q)

theorem Inert.ren (h : Inert a) (ρ : Nat → Nat) : Inert (a.ren ρ) := by
  refine ⟨?_,NonLam.ren h.head ρ⟩
  intro b r
  exact (Stable.top h.fixed) _ (fun i _ => ⟨ρ i,Nat.zero_le _,rfl⟩)
    (by rwa [← ren_as_sub]) |>.trans (ren_as_sub a ρ).symm

theorem lifted (h : ∀ i, Inert (σ i)) : ∀ i, Inert (lift σ i) := by
  rintro (_|i)
  · exact variableImage _
  · exact (h i).ren _

/-- A substituted image can neither change internally nor create a beta
    redex in the surrounding term. Compare Subject.pull for renamings. -/
theorem pull (m : Tm S) (hσ : ∀ i, Inert (σ i)) (h : Par (m.sub σ) b) :
    ∃ u, Par m u ∧ b = u.sub σ := by
  induction m generalizing σ b with
  | var i => exact ⟨_, .var, (hσ i).fixed h.red⟩
  | sort => cases h; exact ⟨_, .sort, rfl⟩
  | lam _ _ i j =>
    cases h with
    | lam r q =>
      obtain ⟨_, p, rfl⟩ := i hσ r
      obtain ⟨_, k, rfl⟩ := j (lifted hσ) q
      exact ⟨_, .lam p k, rfl⟩
  | pi _ _ i j =>
    cases h with
    | pi r q =>
      obtain ⟨_, p, rfl⟩ := i hσ r
      obtain ⟨_, k, rfl⟩ := j (lifted hσ) q
      exact ⟨_, .pi p k, rfl⟩
  | app f a i j =>
    change Par (app (f.sub σ) (a.sub σ)) b at h
    generalize e : f.sub σ = g at h
    cases h with
    | app r q =>
      subst g
      obtain ⟨_, p, rfl⟩ := i hσ r
      obtain ⟨_, k, rfl⟩ := j hσ q
      exact ⟨_, .app p k, rfl⟩
    | beta r q =>
      obtain ⟨_, k, rfl⟩ := j hσ q
      cases f with
      | lam A body =>
        change lam _ _ = _ at e
        cases e
        obtain ⟨_, l, h⟩ := i hσ (.lam (.id _) r)
        cases l with
        | lam _ rb =>
          injection h with _ eb
          rw [eb]
          exact ⟨_, .beta rb k, (sub_inst _ _ _).symm⟩
      | var idx => exact ((hσ idx).head e).elim
      | _ => cases e

theorem stationary (g : ∀ {b}, Red T b → b = T) (h : ∀ i, Inert (σ i))
    (r : Red (T.sub σ) U) : U = T.sub σ := by
  apply r.preserve (Q := fun v => v = T.sub σ) _ rfl
  rintro _ _ rfl p
  obtain ⟨_,l,rfl⟩ := pull T h p
  rw [g l.red]

end FrontierResearch.StationaryArgument
