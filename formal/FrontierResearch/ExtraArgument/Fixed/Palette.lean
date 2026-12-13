import FrontierResearch.ExtraArgument.Early.Short

/-! Separate the sorts e and q from all others in the fixed table Θ.
    The product rules preserve membership of the second input. -/
namespace FrontierResearch.ExtraArgument.Fixed
open Tm Regular SortPaths Uniqueness
open PairWitness (up)
open Early (fixedTable lastArg)

abbrev S := PairWitness.Larger Universal.Code
abbrev T := Tm S
abbrev Θ := fixedTable
def e : S := PairWitness.old none
def q : S := PairWitness.last
def r : S := PairWitness.testSort
def E : T := sort e
def Rr : T := sort r
def N : T := lastArg r

theorem gate : PairWitness.Gate Θ e q r :=
  PairWitness.gate ContextForce.rules.ax (ContextForce.rules.rule none)

variable {Γ : List T} {A B X Y U V L m : T} {s t p : S}

private def Main (s : S) := s = e ∨ s = q

private theorem ax (a : Θ.ax s t) : Main s ↔ Main t := by
  rcases s with _ | (_ | (_ | s)) <;> rcases t with _ | (_ | (_ | t)) <;>
    simp [Main, e, q, PairWitness.old, Θ, fixedTable, PairWitness.extend, Universal.Ω] at a ⊢

private theorem rule (a : Θ.rule s t p) : Main t ↔ Main p := by
  rcases s with _ | (_ | s) <;> rcases t with _ | (_ | (_ | t)) <;>
    rcases p with _ | (_ | (_ | p)) <;>
    simp [Main, e, q, PairWitness.old, Θ, fixedTable, PairWitness.extend, Universal.Ω] at a ⊢

private theorem shared (h : Joint Θ s t) : Main s ↔ Main t := by
  induction h with
  | diag => rfl
  | ax a b => exact (ax a).symm.trans (ax b)
  | prod a b _ _ _ j => exact (rule a).symm.trans (j.trans (rule b))

theorem related (a : D Θ Γ U (sort s)) (b : D Θ Γ V (sort t)) (c : Conv U V)
    (h : t = e ∨ t = q) : s = e ∨ s = q :=
  (shared (joint a b c)).mpr h

private theorem varSort {i} (d : D Θ Γ (var i) X) : ∃ s, D Θ Γ X (sort s) := by
  generalize eq : var i = x at d
  induction d generalizing i with
  | start a => exact ⟨_, .wk a a⟩
  | @wk _ x _ _ _ _ a h _ =>
    cases x with
    | var =>
      obtain ⟨_, k⟩ := h rfl
      exact ⟨_, .wk k a⟩
    | _ => cases eq
  | conv _ _ a _ => exact ⟨_, a⟩
  | reduce bad => cases bad
  | _ => cases eq

theorem isProduct (d : D Θ Γ X (sort q)) : ∃ A B, X = pi A B := by
  cases X with
  | sort s =>
    cases view d with
    | ax h p =>
      cases sortEq p
      rcases s with _ | (_ | _) <;> cases h
  | var =>
    obtain ⟨_, z⟩ := varSort d
    cases view z with | ax a _ => exact (gate.terminal a).elim
  | pi => exact ⟨_, _, rfl⟩
  | lam => exact (noLambda d).elim
  | app => exact (PairWitness.notApp gate d).elim

theorem inputs (a : Θ.rule s t q) : s = e ∧ t = e := by
  rcases s with _ | (_ | s) <;> rcases t with _ | (_ | t) <;> try cases a
  all_goals simp_all [e, PairWitness.old]

theorem alsoE (x : R Θ Γ X (sort s)) (h : s = e ∨ s = q) : R Θ Γ X E := by
  rcases h with rfl | rfl
  · exact x
  obtain ⟨_, _, rfl⟩ := isProduct (Subject.sound x)
  obtain ⟨_, _, a, b, w⟩ := Pair.form x
  obtain ⟨rfl,rfl⟩ := inputs w
  exact .prod a b gate.self

theorem rightE (h : s = e ∨ s = q) (j : p = e ∨ p = q) (w : Θ.rule s t p) :
    t = e := by
  rcases (rule w).mpr j with rfl | rfl
  · rfl
  · rcases h with rfl | rfl <;> rcases j with rfl | rfl <;> cases w

end FrontierResearch.ExtraArgument.Fixed
