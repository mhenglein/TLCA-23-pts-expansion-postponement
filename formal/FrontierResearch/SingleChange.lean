import FrontierResearch.DependentSpineIdentity

namespace FrontierResearch.SingleChange
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open LambdaInput (Cofinal)
open NormalTelescope (prod feed skip dummy system)
open NormalReturn (arr)
open SupplyReturn (Raised Suffix Right layer LayerMap)
open SortWitness (NoPi NoSort)
variable {F G : Tm S → Prop} {o h : Nat}
open NormalTelescope (seven sevenNF sevenFixed ClosedSpecializes)
open ClosedReturn (Lost appendLast)
open DependentDomain (Fit Apart)
variable {lo n : Nat} {W G₀ K D₀ Q : Tm S}

/-- A row of n consecutive products around the literal seven nodes. -/
inductive Ends (e : S) : Nat → Tm S → Prop where
  | last : Ends e 0 (seven e)
  | step {n : Nat} {A T : Tm S} : Ends e n T → Ends e (n+1) (pi A T)

theorem Ends.red (w : Ends e n T) (r : Red T U) : Ends e n U := by
  induction w generalizing U with
  | last => cases (sevenNF _).frozen r; exact .last
  | step _ i =>
    obtain ⟨_, _, rfl, _, k⟩ := r.pi_inv
    exact .step (i k)

theorem Ends.sub (w : Ends e n T) (u : ∀ i, i+n < 2 → σ i = var i) :
    Ends e n (T.sub σ) := by
  induction w generalizing σ with
  | last =>
    have x := u 0 (by decide)
    have y := u 1 (by decide)
    have eq : (seven e).sub σ = seven e := by
      simp only [seven, SortArgument.five, sh, sub, ren, lift, Tm.under, x, y]
    rw [eq]
    exact .last
  | @step n A T _ i =>
    apply Ends.step
    apply i
    intro j h
    cases j with
    | zero => rfl
    | succ j => rw [lift, u _ (by omega)]; rfl

theorem Ends.applied (w : Ends e n T) (d : Blocks P Z Γ σ) (b : 2 ≤ Γ.length + n) :
    Ends e n (T.sub σ) := by
  apply w.sub
  suffices ∀ i, i < Γ.length → σ i = var i from fun i h => this i (by omega)
  clear b
  induction d with
  | base => intro i h; cases h
  | more _ _ _ j =>
    rintro (_|i) h
    · rfl
    · rw [lift, j _ (Nat.lt_of_succ_lt_succ h)]; rfl

def SomeSort (P : Spec S) (Γ : List (Tm S)) (m : Tm S) :=
  ∃ V p, Red m V ∧ R P Γ V (sort p)

theorem lost (h : ¬ SomeSort P Γ m) : Lost P Γ m :=
  fun r _ y => h ⟨_, _, r, y⟩

/-- One declaration changes in an otherwise fixed context. -/
structure Change (P : Spec S) (Γ : List (Tm S)) (A Y C : Tm S) : Prop where
  before : ∃ p, R P Γ (pi A C) (sort p)
  after : ∃ s, R P Γ Y (sort s)
  compatible : Conv A Y
  no : Lost P (Y :: Γ) C

theorem Change.ordinary (w : Change P Γ A Y C) :
    ∃ s, D P (Y :: Γ) C (sort s) := by
  obtain ⟨_, u⟩ := w.before
  obtain ⟨_, y⟩ := w.after
  obtain ⟨_, _, k, t, _⟩ := Pair.form u
  exact ⟨_, DependentSpine.under (Subject.sound t) (Subject.sound k) y w.compatible⟩

theorem Change.notEP (w : Change P Γ A Y C) : ¬ EP P := by
  obtain ⟨_, d⟩ := w.ordinary
  exact fun h => w.no .refl _ (Repair.exactSort (Repair.drop (h _ _ _ d)))

theorem Change.notCofinal (w : Change P Γ A Y C) : ¬ Cofinal P Γ (pi A C) := by
  obtain ⟨_, y⟩ := w.after
  intro v
  obtain ⟨_, _, r, z⟩ := ClosedReturn.reopen v y w.compatible.symm .refl
  exact w.no r _ z


end FrontierResearch.SingleChange
