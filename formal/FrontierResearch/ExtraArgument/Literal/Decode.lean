import FrontierResearch.ExtraArgument.Literal.Seed
import FrontierResearch.TypeEquation

/-! The names in compact terms stand only for closed terms. Interpret
    them before making any claim of typing or PTS reduction. -/
namespace FrontierResearch.ExtraArgument.Literal
open Tm Regular
open Delay (P)
open FrontierResearch.Stream (Closed)

abbrev Env := Nat → Loop.Term
abbrev Table := List (Term × Term)

def read (φ : Env) : Term → Loop.Term
  | sort i => φ i
  | var i => var i
  | app a b => app (read φ a) (read φ b)
  | pi a b => pi (read φ a) (read φ b)
  | lam a b => lam (read φ a) (read φ b)

def fits (k : Nat) : Term → Bool
  | sort i => decide (i ≤ k)
  | var _ => true
  | app a b | pi a b | lam a b => fits k a && fits k b

structure Means (L : Table) (φ : Env) : Prop where
  star : φ 0 = Loop.s
  closed : ∀ i, Closed (φ i)
  entries : ∀ {i m T}, L[i]? = some (m,T) →
    fits L.length m = true ∧ fits L.length T = true ∧
    φ (i+1) = read φ m ∧ R P [] (φ (i+1)) (read φ T)

variable {φ : Env} {L₀ : Table} {m T : Term}

theorem empty : Means [] (fun _ => Loop.s) :=
  ⟨rfl, fun _ _ => rfl, by intro i m T h; cases i <;> cases h⟩

private theorem sameRead {ψ : Env} {n : Nat} (h : ∀ i, i ≤ n → ψ i = φ i)
    (g : fits n m = true) : read ψ m = read φ m := by
  induction m with
  | var => rfl
  | sort i => exact h i (of_decide_eq_true g)
  | _ =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp g
    simp only [read]
    congr 1 <;> solve_by_elim

private theorem larger {n : Nat} (g : fits n m = true) : fits (n+1) m = true := by
  induction m with
  | var => rfl
  | sort i => exact decide_eq_true (Nat.le_succ_of_le (of_decide_eq_true g))
  | _ => simp only [fits, Bool.and_eq_true] at *; exact ⟨by solve_by_elim [And.left], by solve_by_elim [And.right]⟩

def add (φ : Env) (n : Nat) (m : Term) : Env :=
  fun i => if i = n+1 then read φ m else φ i

theorem Means.more (g : Means L₀ φ) (a : fits L₀.length m = true)
    (b : fits L₀.length T = true) (h : R P [] (read φ m) (read φ T)) :
    Means (L₀ ++ [(m,T)]) (add φ L₀.length m) := by
  have eq : ∀ i, i ≤ L₀.length → add φ L₀.length m i = φ i := by
    intro i hi
    exact if_neg (Nat.ne_of_lt (Nat.lt_succ_of_le hi))
  refine ⟨(eq 0 (Nat.zero_le _)).trans g.star, ?_, ?_⟩
  · intro i
    unfold add
    split
    · exact TypeEquation.closed h
    · exact g.closed i
  intro i u A lookup
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.zero_add]
  by_cases l : i < L₀.length
  · rw [List.getElem?_append_left l] at lookup
    obtain ⟨x, y, z, t⟩ := g.entries lookup
    rw [sameRead eq x, sameRead eq y, eq (i+1) l]
    exact ⟨larger x, larger y, z, t⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_gt l)] at lookup
    cases sub : i - L₀.length with
    | succ j => simp [sub] at lookup
    | zero =>
      have e : i = L₀.length := Nat.le_antisymm (Nat.le_of_sub_eq_zero sub) (Nat.le_of_not_gt l)
      rw [sub] at lookup
      cases lookup
      subst i
      rw [sameRead eq a, sameRead eq b]
      simp only [add, if_true]
      exact ⟨larger a, larger b, trivial, h⟩

theorem readRen (g : ∀ i, Closed (φ i)) (a : Term) (ρ : Nat → Nat) :
    read φ (a.ren ρ) = (read φ a).ren ρ := by
  induction a generalizing ρ with
  | sort i => exact ((g i).renames _).symm
  | _ => simp only [ren, read, *]

private theorem readSub (g : ∀ i, Closed (φ i)) (a : Term) (σ : Nat → Term) :
    read φ (a.sub σ) = (read φ a).sub (fun i => read φ (σ i)) := by
  have aux (σ : Nat → Term) :
      (fun i => read φ (lift σ i)) = lift (fun i => read φ (σ i)) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => exact readRen g _ _
  induction a generalizing σ with
  | sort i => exact (g i _).symm
  | _ => simp only [sub, read, *]

theorem readInst (g : ∀ i, Closed (φ i)) (a b : Term) :
    read φ (a.inst b) = (read φ a).inst (read φ b) := by
  have aux : (fun i => read φ (single b i)) = single (read φ b) := by
    funext i; cases i <;> rfl
  rw [inst, readSub g, aux]
  rfl

theorem readRed (g : ∀ i, Closed (φ i)) (r : Red m T) : Red (read φ m) (read φ T) := by
  induction r with
  | refl => exact .refl
  | trans _ _ i j => exact .trans i j
  | beta => rw [readInst g]; exact .beta
  | app _ _ i j => exact .app i j
  | pi _ _ i j => exact .pi i j
  | lam _ _ i j => exact .lam i j

end FrontierResearch.ExtraArgument.Literal
