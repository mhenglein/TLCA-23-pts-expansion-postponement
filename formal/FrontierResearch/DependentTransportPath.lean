import FrontierResearch.DependentTransportSpine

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

/-- Keep the actual variable from the initial supply. Under later
    binders both its image and the expected type are weakened. -/
inductive Seed (P : Spec S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) :
    List (Tm S) → Tm S → Tm S → Prop where
  | first {i : Nat} {T : Tm S} : Lookup Z i T → Seed P Z Γ σ Γ (σ i) (dev (T.sub σ))
  | up {Δ : List (Tm S)} {m T A : Tm S} {s : S} : Seed P Z Γ σ Δ m T → R P Δ A (sort s) →
      Seed P Z Γ σ (A :: Δ) (sh m) (sh T)

variable {F : List (Tm S) → Tm S → Tm S → Prop}

/-- Follow the changed assignment. At an application follow only the
    function, at an abstraction only the body. Every stage records the
    actual term with a convertible assignment and no exact assignment. -/
inductive Path (P : Spec S) (Ξ : List (Tm S)) (F : List (Tm S) → Tm S → Tm S → Prop) :
    List (Tm S) → Tm S → Tm S → Prop where
  | start {Γ : List (Tm S)} {m T : Tm S} : F Γ m T → Matchable P Γ m T → (¬ R P Γ m T) → Path P Ξ F Γ m T
  | project {Γ : List (Tm S)} {m T U : Tm S} : Path P Ξ F Γ m T → Red T U → (¬ R P Γ m U) → Path P Ξ F Γ m U
  | call {Γ : List (Tm S)} {f A B a m : Tm S} : Path P Ξ F Γ f (pi A B) → Matchable P Γ a A →
      (m = app f a ∨ ∃ L b, f = lam L b ∧ m = inst b a) →
      Matchable P Γ m (B.inst a) → (¬ R P Γ m (B.inst a)) → Path P Ξ F Γ m (B.inst a)
  | wrap {Γ : List (Tm S)} {A b B : Tm S} {s : S} : Path P Ξ F (A :: Γ) b B → R P Γ (pi A B) (sort s) →
      (∃ Δ, Γ = Δ ++ Ξ) → Close P Γ A b B → (¬ R P Γ (lam A b) (pi A B)) → Path P Ξ F Γ (lam A b) (pi A B)

theorem Path.matchable (h : Path P Ξ F Γ m T) : Matchable P Γ m T := by
  induction h with
  | start _ g _ | call _ _ _ g _ => exact g
  | project _ r _ j => exact j.project r
  | wrap _ _ _ u _ => exact u.typed

theorem Path.miss (h : Path P Ξ F Γ m T) : ¬ R P Γ m T := by
  cases h <;> assumption

/-- A path ends at the premise of a real abstraction. No choice of
    convertible body assignment or product rule repairs this step. -/
def Blocked (P : Spec S) (Ξ : List (Tm S)) (F : List (Tm S) → Tm S → Tm S → Prop) :=
  ∃ Γ A b T s, (∃ Δ, Γ = Δ ++ Ξ) ∧ R P Γ (pi A T) (sort s) ∧ Path P Ξ F (A :: Γ) b T ∧ ¬ Close P Γ A b T

def Carry (P : Spec S) (Ξ : List (Tm S)) (F : List (Tm S) → Tm S → Tm S → Prop)
    (Γ : List (Tm S)) (m T : Tm S) := R P Γ m T ∨ Path P Ξ F Γ m T

theorem Carry.matchable (h : Carry P Ξ F Γ m T) : Matchable P Γ m T :=
  h.elim Matchable.exact Path.matchable

theorem Carry.project (h : Carry P Ξ F Γ m T) (r : Red T U) : Carry P Ξ F Γ m U := by
  rcases h with x | p
  · exact .inl (.reduce rfl x r)
  by_cases g : R P Γ m U
  · exact .inl g
  · exact .inr (.project p r g)

theorem Carry.wrap (h : Carry P Ξ F (A :: Γ) b T) (x : R P Γ (pi A T) (sort s))
    (a : ∃ Δ, Γ = Δ ++ Ξ) (u : ¬ Blocked P Ξ F) : Carry P Ξ F Γ (lam A b) (pi A T) := by
  by_cases k : R P Γ (lam A b) (pi A T)
  · exact .inl k
  rcases h with y | p
  · exact (k (.abs y x)).elim
  · by_cases g : Close P Γ A b T
    · exact .inr (.wrap p x a g k)
    · exact (u ⟨_, _, _, _, _, a, x, p, g⟩).elim


end FrontierResearch.DependentTransport
