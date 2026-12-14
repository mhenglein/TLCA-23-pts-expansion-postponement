import LiftCycle

namespace FrontierResearch.SortLift
open Tm Regular Uniqueness SortPaths LambdaInput
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {m n T U A B E X Y a : Tm S} {p q s t i j k l : S} {σ τ : Nat → Tm S}

variable {v w : S × S} {lo : Nat}

def Ranked (P : Spec S) :=
  ∃ r : S × S → Nat,
    (∀ ⦃x y⦄, Edge P False x y → r y ≤ r x) ∧
    (∀ ⦃x y⦄, Edge P True x y → r y < r x)

theorem noLoss (fin : FiniteInputs P) (g : Ranked P) (h : Loss P v) : False := by
  obtain ⟨r, weak, strict⟩ := g
  suffices ∀ (n : Nat) (x : S × S), r x < n → Loss P x → False from
    this (r v + 1) v (Nat.lt_succ_self _) h
  intro n
  induction n with
  | zero => exact fun x h => (Nat.not_lt_zero _ h).elim
  | succ n ih =>
    intro x b y
    obtain ⟨a, c, path, e, z⟩ := (escape fin y).finish
    have down : r a ≤ r x := by
      clear b y e
      induction path with
      | nil => exact .refl
      | cons _ d _ k => exact Nat.le_trans k (weak d)
    exact ih c (Nat.lt_of_lt_of_le (strict e) (Nat.le_trans down (Nat.le_of_lt_succ b))) z

/-- A sufficient condition allowing unrelated pairs at the same output. -/
def UniqueInputs (P : Spec S) :=
  ∀ ⦃a b i j p⦄, P.rule a b p → P.rule i j p →
    Joint P i a → Joint P j b → i = a ∧ j = b

theorem uniqueRanked (h : UniqueInputs P) : Ranked P := by
  refine ⟨fun _ => 0, fun _ _ _ => Nat.le_refl _, ?_⟩
  intro x y e
  cases e with
  | left f _ m => exact (m trivial (h f.before f.after f.firstOld f.secondOld).1).elim
  | right f _ m => exact (m trivial (h f.before f.after f.firstOld f.secondOld).2).elim

theorem transferFixed (fin : FiniteInputs P) (g : Ranked P) (c : Stays P Γ m p)
    (d : D P Γ n (sort q)) (e : Conv m n) : Stays P Γ m q := by
  obtain ⟨_, x, y⟩ := e.join
  apply Stays.up (r := x)
  exact Classical.byContradiction fun bad =>
    noLoss fin g (v := (p,q)) ⟨_, _, c.red x, Subject.reduction d y, bad⟩

/-- The cofinal R sort may vary. Every ordinary sort of a convertible
    expression then occurs cofinally, unless the table contains a cycle. -/
theorem transfer (fin : Palette S) (g : ¬ Cycle P) (c : Cofinal P Γ m)
    (d : D P Γ n (sort q)) (e : Conv m n) : Stays P Γ m q := by
  obtain ⟨p, s⟩ := stable fin c
  obtain ⟨_, x, y⟩ := e.join
  apply Stays.up (r := x)
  exact Classical.byContradiction fun bad =>
    g (cycle fin (v := (p,q)) ⟨_, _, s.red x, Subject.reduction d y, bad⟩)

theorem conflictLoss (fin : Palette S) (h : Conflict P lo) : ∃ v, Loss P v := by
  obtain ⟨Γ, A, B, _, _, q, _, _, _, _, d, _, c, no⟩ := h
  obtain ⟨p, s⟩ := stable fin c
  refine ⟨(p,q), Γ, pi A B, s, d, ?_⟩
  intro y
  obtain ⟨_, r, z⟩ := y .refl
  exact no r z

theorem conflictCycle (fin : Palette S) (h : Conflict P lo) : Cycle P := by
  obtain ⟨_, x⟩ := conflictLoss fin h
  exact cycle fin x

theorem remaining (fin : Palette S) (g : ¬ Cycle P ∨ Ranked P) (lo : Nat) :
    ¬ EP P ↔ Gone P lo ∨ AtLambda P lo := by
  refine ⟨fun bad => ?_, fun h => enough (.inr h)⟩
  rcases necessary bad lo with h | y
  · obtain ⟨_, z⟩ := conflictLoss fin h
    rcases g with h | h
    · exact (h (cycle fin z)).elim
    · exact (noLoss (finiteInputs fin) h z).elim
  · exact y

end FrontierResearch.SortLift
