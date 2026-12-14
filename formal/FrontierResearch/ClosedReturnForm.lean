import FrontierResearch.ClosedReturnBoundary

namespace FrontierResearch.ClosedReturn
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

open Delay (advance)
open NormalTelescope (closeProd closeAbs)

/-- The outer lambda calls its variable exactly once, at closed
    normal arguments. The inner lambda binds precisely the telescope. -/
def Shape (P : Spec S) (e : S) (L b a : Tm S) :=
  ∃ Z E σ, 0 < Z.length ∧ Tel P Z ∧ Supply P Z [] σ ∧
    R P Z E (sort e) ∧ NF E ∧
    L = prod Z (sort e) ∧ b = run Z σ ∧ a = NormalTelescope.abs Z E

def Counter (P : Spec S) (e : S) :=
  ∃ L b a, Shape P e L b a ∧ Failure P e L b a

theorem extract (r : Rules P e) (h : ¬ Closed P e) : Counter P e := by
  apply Classical.byContradiction
  intro n
  apply h
  intro Z E σ z x v d
  by_cases l : 0 < Z.length
  · obtain ⟨f, w⟩ := runTyped r z d
    have t : Data P e (prod Z (sort e)) (run Z σ) (NormalTelescope.abs Z E) :=
      ⟨closeProd r z (z.valid.sorts r.ax), f, closeAbs r z x (z.valid.sorts r.ax), w, z.normalAbs v⟩
    apply Classical.byContradiction
    intro no
    exact n ⟨_, _, _, ⟨_, _, _, l, z, d, x, v, rfl, rfl, rfl⟩,
      Miss.failure r ⟨t, fun k => no (k.red (runRed r z x σ))⟩⟩
  · cases Z with
    | cons => exact (l (Nat.zero_lt_succ _)).elim
    | nil =>
      rw [NormalTelescope.closed x]
      intro V w
      cases v.frozen w
      exact ⟨_, _, .refl, x⟩

theorem Counter.refutes (h : Counter P e) : ¬ EP P := by
  obtain ⟨_, _, _, _, k⟩ := h
  exact k.refutes

theorem universalCounter :
    (¬ ∀ (I : Type u) (H : Spec I), EP H) ↔ Counter system none :=
  ⟨fun h => extract NormalTelescope.rules (fun x => h (universal.mpr x)),
    fun h d => h.refutes (NormalTelescope.systemEP d)⟩

theorem singleCounter : (¬ EP Delay.P) ↔ Counter Delay.P () :=
  ⟨fun h => extract NormalTelescope.starRules (fun x => h (single.mpr x)), Counter.refutes⟩

/-- It suffices to rule out a single missing R sort along the
    deterministic sequence. No test of all later reducts is required. -/
def Check (P : Spec S) (e : S) :=
  ∀ {L b a}, Shape P e L b a → Data P e L b a →
    ∀ k, 3 ≤ k → ∃ t, R P [] (advance k (app (lam L b) a)) (sort t)

theorem checkEP (h : EP P) : Check P e := by
  intro L b a _ t k _
  have d := Subject.reduction (Subject.sound t.invoke) (Budget.later (Nat.zero_le k) _)
  exact ⟨_, Repair.exactSort (Repair.drop (h _ _ _ d))⟩

theorem check (h : Check P e) : ¬ Counter P e := by
  rintro ⟨_, _, _, s, f⟩
  obtain ⟨_, w, n⟩ := f.loss
  obtain ⟨_, v⟩ := h s f.toData _ w
  exact n .refl _ v

theorem universalCheck : (∀ (I : Type u) (H : Spec I), EP H) ↔ Check system none :=
  ⟨fun d => checkEP (NormalTelescope.systemEP d),
    fun h => Classical.byContradiction fun t => check h (universalCounter.mp t)⟩

theorem singleCheck : EP Delay.P ↔ Check Delay.P () :=
  ⟨checkEP, fun h => Classical.byContradiction fun t => check h (singleCounter.mp t)⟩


end FrontierResearch.ClosedReturn
