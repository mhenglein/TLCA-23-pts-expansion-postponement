import FrontierResearch.Directed

/- Graph controls only. No choice of a PTS realizing these graphs is assumed. -/
namespace FrontierResearch.DirectedTest
open Directed

def fork (i j : Fin 3) := i.val < j.val

theorem onePair : Positive fork 0 2 false ∧ Positive fork 0 2 true :=
  ⟨⟨1, by unfold fork; decide, .snoc .nil (by unfold fork; decide)⟩, ⟨2, by unfold fork; decide, .nil⟩⟩

private theorem increases {α : Type} {E : α → α → Prop} {i j : α} {p : Bool}
    (r : α → Nat) (up : ∀ {a b}, E a b → r a < r b) (h : Positive E i j p) :
    r i < r j := by
  obtain ⟨z, e, w⟩ := h
  have le {a b q} (u : Walk E a b q) : r a ≤ r b := by
    induction u with
    | nil => exact Nat.le_refl _
    | snoc _ k ih => exact Nat.le_trans ih (Nat.le_of_lt (up k))
  exact Nat.lt_of_lt_of_le (up e) (le w)

theorem stops : ¬ Repeated fork := by
  rintro ⟨f,h⟩
  have inc (n : Nat) := increases Fin.val (fun k => k) (h n).1
  have a : (f 0).val < (f 1).val := inc 0
  have b : (f 1).val < (f 2).val := inc 1
  have c : (f 2).val < (f 3).val := inc 2
  omega

abbrev later (i j : Nat) := i < j

/-- The order graph on the naturals (Yablo). -/
theorem forever : Repeated later := by
  refine ⟨fun n => 2*n, fun n => ?_⟩
  have i : later (2*n) (2*n+1) := Nat.lt_succ_self _
  have j : later (2*n+1) (2*(n+1)) := by unfold later; omega
  exact ⟨⟨_, i, .snoc .nil j⟩, ⟨_, Nat.lt_trans i j, .nil⟩⟩

theorem noReturn {i p} : ¬ Positive later i i p :=
  fun h => Nat.lt_irrefl i (increases id (fun k => k) h)

/-- For this control only, acceptance means no outgoing neighbour
    is accepted. A fixed point is precisely a digraph kernel. -/
def Kernel {α : Type} (E : α → α → Prop) (K : α → Prop) :=
  ∀ i, K i ↔ ∀ j, E i j → ¬ K j

theorem forkKernel : Kernel fork (fun i => i.val = 2) := by
  intro i
  constructor
  · intro eq j h k
    unfold fork at h
    omega
  · intro h
    by_cases e : i.val = 2
    · exact e
    · have a : fork i 2 := by change i.val < 2; omega
      exact (h 2 a rfl).elim

theorem noKernel : ¬ ∃ K, Kernel later K := by
  rintro ⟨K,h⟩
  have out (i) : ¬ K i := by
    intro yes
    have no := (h i).mp yes
    exact no (i+1) (Nat.lt_succ_self _) ((h _).mpr
      (fun j t => no j (Nat.lt_trans (Nat.lt_succ_self _) t)))
  exact out 0 ((h 0).mpr (fun j _ => out j))

/-- Keeping only jumps of one and two preserves the repeated pairs
    while restoring a kernel. -/
def short (i j : Nat) := j = i+1 ∨ j = i+2

theorem shortPairs : Repeated short := by
  refine ⟨fun n => 2*n, fun n => ?_⟩
  have u : short (2*n) (2*n+1) := .inl rfl
  have v : short (2*n+1) (2*(n+1)) := .inl (by omega)
  have w : short (2*n) (2*(n+1)) := .inr (by omega)
  exact ⟨⟨_, u, .snoc .nil v⟩, ⟨_, w, .nil⟩⟩

theorem shortKernel : Kernel short (fun i => i % 3 = 0) := by
  intro i
  constructor
  · rintro e j (rfl | rfl) d <;> omega
  · intro h
    have a := h (i+1) (.inl rfl)
    have b := h (i+2) (.inr rfl)
    omega

end FrontierResearch.DirectedTest
