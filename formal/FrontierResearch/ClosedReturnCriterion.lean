import FrontierResearch.ClosedReturnFixed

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
open SupplyReturn (Allowed Dependent)

/-- A counterexample can be sought among bodies applying the one
    variable three times, first to a closed type and then to two
    closed normal lambdas. -/
def Eligible (P : Spec S) (e : S) (L b a : Tm S) :=
  Shape P e L b a ∧ Data P e L b a ∧ (∃ A c, a = lam A c) ∧
    (¬ Allowed (lam L b) (arr L (sort e))) ∧ (¬ Allowed a L) ∧
    Dependent L ∧ Demand.Uses 0 b ∧ DependentTransport.Hit P [] (Tm.single a) b

theorem eligible (s : Shape P e L b a) (g : Failure P e L b a) :
    Eligible P e L b a :=
  ⟨s, g.toData, g.lambda, g.noLeft, g.noRight, g.dependent, g.active, g.inner⟩

def Six (P : Spec S) (e : S) :=
  ∀ {L b a}, Eligible P e L b a → ∀ k, 6 ≤ k →
    ∃ t, R P [] (advance k (test e L (lam L b) a)) (sort t)

def Tail (P : Spec S) (e : S) :=
  ∃ L b a, Eligible P e L b a ∧
    ∃ k, 6 ≤ k ∧ Lost P [] (advance k (test e L (lam L b) a))

theorem lostTail (r : Rules P e) (w : Counter P e) : Tail P e := by
  obtain ⟨_, _, _, s, f⟩ := w
  obtain ⟨k, l, u⟩ := f.loss
  refine ⟨_, _, _, eligible s f, 3 + k, by omega, ?_⟩
  rw [revealMore r f.toData]
  exact u

theorem noTail (h : Six P e) : ¬ Tail P e := by
  rintro ⟨_, _, _, w, _, l, n⟩
  obtain ⟨_, y⟩ := h w _ l
  exact n .refl _ y

theorem six (r : Rules P e) (p : EP P) : Six P e := by
  intro L b a x k _
  have h := toFixed r x.2.1
  have d := Subject.reduction (Subject.sound h.invoke) (Budget.later (Nat.zero_le k) _)
  exact ⟨_, Repair.exactSort (Repair.drop (p _ _ _ d))⟩

theorem universalSix : (∀ (I : Type u) (Q : Spec I), EP Q) ↔ Six system none :=
  ⟨fun t => six NormalTelescope.rules (NormalTelescope.systemEP t),
    fun h => Classical.byContradiction fun k =>
      noTail h (lostTail NormalTelescope.rules (universalCounter.mp k))⟩

theorem singleSix : EP Delay.P ↔ Six Delay.P () :=
  ⟨six NormalTelescope.starRules, fun h => Classical.byContradiction fun k =>
    noTail h (lostTail NormalTelescope.starRules (singleCounter.mp k))⟩

theorem universalTail : (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Tail system none :=
  ⟨fun h => lostTail NormalTelescope.rules (universalCounter.mp h),
    fun h t => noTail (universalSix.mp t) h⟩

theorem singleTail : (¬ EP Delay.P) ↔ Tail Delay.P () :=
  ⟨fun h => lostTail NormalTelescope.starRules (singleCounter.mp h),
    fun h t => noTail (singleSix.mp t) h⟩


end FrontierResearch.ClosedReturn
