import FrontierResearch.DependentTransportBinder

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

variable {F : List (Tm S) → Tm S → Tm S → Prop}

/-- Even a nonnormal argument is harmless if it can itself be
    improved to an admissible normal input with a matching type. -/
def CanContinue (P : Spec S) (Γ : List (Tm S)) (a A : Tm S) :=
  ∃ v, Red a v ∧ NF v ∧ Matchable P Γ v A ∧ Allowed v A

theorem improve (x : Matchable P Γ f (pi A B)) (d : Reaches P Γ (pi A B))
    (h : CanContinue P Γ a A) : Reaches P Γ (B.inst a) := by
  obtain ⟨_, r, n, m, k⟩ := h
  exact below (continueCall x m d n k) (.symm (.red (Root.arg _ r)))

/-- Three possible first losses of normal representatives. The second
    and third exhibit the preceding path, not just the final judgment. -/
inductive Loss (P : Spec S) (Ξ : List (Tm S)) (F : List (Tm S) → Tm S → Tm S → Prop) :
    Prop where
  | input {Γ : List (Tm S)} {m T : Tm S} :
      F Γ m T → (¬ R P Γ m T) → (¬ Reaches P Γ T) → Loss P Ξ F
  | call {Γ : List (Tm S)} {f a A B : Tm S} :
      Path P Ξ F Γ f (pi A B) → Reaches P Γ (pi A B) → Matchable P Γ a A →
      (¬ CanContinue P Γ a A) → (∀ C, B ≠ sh C) → (¬ Reaches P Γ (B.inst a)) → Loss P Ξ F
  | binder {Γ : List (Tm S)} {A b B : Tm S} {s : S} :
      Path P Ξ F (A :: Γ) b B → Reaches P (A :: Γ) B → R P Γ (pi A B) (sort s) →
      (¬ Flexible P Γ A) → (¬ Reaches P Γ (pi A B)) → Loss P Ξ F

theorem loss (p : Path P Ξ F Γ m T) (h : ¬ Reaches P Γ T) : Loss P Ξ F := by
  induction p with
  | start g _ u => exact .input g u h
  | project _ r _ k => exact k (fun w => h (below w (.red r)))
  | @call Γ f A B a m g x _ _ _ k =>
    by_cases d : Reaches P Γ (pi A B)
    · exact .call g d x (fun v => h (improve g.matchable d v))
        (fun C e => h (ignored g.matchable x d ⟨C, e⟩)) h
    · exact k d
  | @wrap Γ A b B s g y _ _ _ k =>
    by_cases d : Reaches P (A :: Γ) B
    · exact .binder g d y (fun v => h (rebuild y v d)) h
    · exact k d

theorem Blocked.loss (h : Blocked P Ξ F) : Loss P Ξ F := by
  obtain ⟨_, _, _, _, _, _, x, p, v⟩ := h
  exact DependentTransport.loss p (fun k => v (closeNormal x p.matchable k))

/-- A blocked path is sufficient for an actual failure of historical EP
    in this specification, possibly on a different subject. -/
theorem Blocked.refutes (h : Blocked P Ξ F) : ¬ EP P := by
  obtain ⟨Γ, A, b, T, s, _, x, p, v⟩ := h
  obtain ⟨U, y, c⟩ := p.matchable
  obtain ⟨_, g⟩ := codomain x
  have a : D P (A :: Γ) b T := .conv rfl (Subject.sound y) (Subject.sound g) c
  intro e
  obtain ⟨_, r, w⟩ := Repair.drop (e _ _ _ (.abs a (Subject.sound x)))
  obtain ⟨_, _, k, l, z⟩ := Repair.generation w
  exact v ⟨_, _, l, (Uniqueness.piParts ((Conv.red k).trans (.symm (.red r)))).2, z⟩


end FrontierResearch.DependentTransport
