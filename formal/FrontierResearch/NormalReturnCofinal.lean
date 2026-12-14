import FrontierResearch.NormalReturnDevelopment
import FrontierResearch.NormalReturnTyping
import FrontierResearch.LambdaInput

namespace FrontierResearch.NormalReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A B T L b m n f g a c : Tm S} {s : S}
  {k l : Nat → Bool} {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat}

open LambdaInput (Cofinal)

theorem singleImages (v : NF a) (h : Ready a) : Images one (single a) where
  nf := by
    rintro (_|i)
    · exact v
    · exact .var
  heads := by
    rintro (_|i) z
    · exact h
    · cases z
  plain := by
    rintro (_|i) z
    · cases z
    · intro _ _ e; cases e

/-- The product may change on both sides. A lambda may erase or
    duplicate parameters. Its free variables remain in Γ. -/
theorem cofinal (x : R P Γ a A) (v : NF a) (h : Ready a)
    (c : Cofinal P Γ (pi A B)) : Cofinal P Γ (B.inst a) := by
  intro V d
  obtain ⟨U, z, r⟩ := cover (m := B) (singleImages v h) d
  obtain ⟨_, _, t, y⟩ := c (.pi .refl z)
  obtain ⟨_, _, rfl, l, q⟩ := t.pi_inv
  obtain ⟨_, g⟩ := codomain y
  exact ⟨_, _, r.trans (reduce one (single a) q), typed g (singleEnv (.reduce rfl x l) h)⟩

theorem normal (x : R P Γ a A) (v : NF a) (h : Ready a) (c : Cofinal P Γ (pi A B))
    (r : Red (B.inst a) n) (w : NF n) : ∃ t, R P Γ n (sort t) := by
  obtain ⟨_, _, u, y⟩ := cofinal x v h c r
  cases w.frozen u
  exact ⟨_, y⟩

/-- At a normal endpoint the original ordinary sort, if specified,
    is also recovered. The specification need not be functional. -/
theorem exactSort (x : R P Γ a A) (v : NF a) (h : Ready a) (c : Cofinal P Γ (pi A B))
    (r : Red (B.inst a) n) (w : NF n) (d : D P Γ (B.inst a) (sort s)) :
    R P Γ n (sort s) := by
  obtain ⟨_, y⟩ := normal x v h c r w
  exact w.retype y (Subject.reduction d r)

end FrontierResearch.NormalReturn
