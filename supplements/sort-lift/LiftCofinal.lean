import FrontierResearch.LambdaInputCriterion
import FrontierResearch.SortPaths
import FrontierResearch.ContextForce
import FrontierResearch.Barrier

namespace FrontierResearch.SortLift
open Tm Regular Uniqueness SortPaths LambdaInput
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {m n T U A B E X Y a : Tm S} {p q s t i j k l : S} {σ τ : Nat → Tm S}

/-- Occurrence after every request, possibly at a further reduct. -/
def Often (m : Tm S) (Q : Tm S → Prop) :=
  ∀ ⦃V⦄, Red m V → ∃ U, Red V U ∧ Q U

theorem Often.red {Q : Tm S → Prop} (x : Often m Q) (r : Red m n) : Often n Q :=
  fun _ h => x (r.trans h)

theorem Often.up {Q : Tm S → Prop} (x : Often n Q) (r : Red m n) : Often m Q := by
  intro V d
  obtain ⟨_, a, b⟩ := ((Conv.red d).symm.trans (.red r)).join
  obtain ⟨_, c, z⟩ := x b
  exact ⟨_, a.trans c, z⟩

theorem Often.pick {α : Type u} (Q : α → Tm S → Prop) (xs : List α)
    (h : Often m (fun x => ∃ i ∈ xs, Q i x)) : ∃ i ∈ xs, Often m (Q i) := by
  induction xs generalizing m with
  | nil =>
    obtain ⟨_, _, _, y, _⟩ := h .refl
    cases y
  | cons a xs ih =>
    by_cases r : Often m (Q a)
    · exact ⟨a, .head _, r⟩
    have cut : ∃ V, Red m V ∧ ∀ ⦃U⦄, Red V U → ¬ Q a U := by
      apply Classical.byContradiction
      intro no
      exact r (fun V d => Classical.byContradiction fun e =>
        no ⟨_, d, fun _ w z => e ⟨_, w, z⟩⟩)
    obtain ⟨V, d, miss⟩ := cut
    have z : Often V (fun x => ∃ i ∈ xs, Q i x) := by
      intro W u
      obtain ⟨_, w, b, v, y⟩ := h (d.trans u)
      rcases List.mem_cons.mp v with rfl | f
      · exact (miss (u.trans w) y).elim
      · exact ⟨_, w, _, f, y⟩
    obtain ⟨b, v, y⟩ := ih z
    exact ⟨b, .tail _ v, y.up d⟩

def Stays (P : Spec S) (Γ : List (Tm S)) (m : Tm S) (p : S) :=
  Often m (fun x => R P Γ x (sort p))

theorem Stays.red (h : Stays P Γ m p) (r : Red m n) : Stays P Γ n p := Often.red h r
theorem Stays.up (h : Stays P Γ n p) (r : Red m n) : Stays P Γ m p := Often.up h r

def Palette (S : Type u) := ∃ L : List S, ∀ p, p ∈ L

theorem stable (fin : Palette S) (c : Cofinal P Γ m) : ∃ p, Stays P Γ m p := by
  obtain ⟨L, mem⟩ := fin
  have h : Often m (fun x => ∃ p ∈ L, R P Γ x (sort p)) := by
    intro V d
    obtain ⟨_, p, b, t⟩ := c d
    exact ⟨_, b, p, mem _, t⟩
  obtain ⟨p, _, u⟩ := Often.pick (fun p x => R P Γ x (sort p)) L h
  exact ⟨_, u⟩

/-- Finite alternatives per product output suffice for fixed-sort transfer. -/
def FiniteInputs (P : Spec S) :=
  ∀ p, ∃ L : List (S × S), ∀ ⦃i j⦄, P.rule i j p → (i,j) ∈ L

theorem finiteInputs (f : Palette S) : FiniteInputs P := by
  obtain ⟨L, mem⟩ := f
  exact fun _ => ⟨L.flatMap (fun i => L.map (fun j => (i,j))), fun i j _ =>
    List.mem_flatMap.mpr ⟨i, mem _, List.mem_map.mpr ⟨j, mem _, rfl⟩⟩⟩

end FrontierResearch.SortLift
