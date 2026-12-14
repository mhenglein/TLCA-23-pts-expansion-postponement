import FrontierResearch.SupplyReturnMixedTyping

namespace FrontierResearch.SupplyReturn
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalReturn (one)
open NormalTelescope (Tel Supply tail)

/-- The earliest variable not covered by either method. Older
    variables have larger indices. Its requested assignment already
    has an R sort after one development. -/
def Gap (P : Spec S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) :=
  ∃ i T, Lookup Z i T ∧ (∃ s, R P Γ (dev (T.sub σ)) (sort s)) ∧
    (¬ R P Γ (σ i) (dev (T.sub σ))) ∧ (¬ Alternative P Γ (σ i) (T.sub σ)) ∧
    ∀ {j U}, Lookup Z j U → i < j →
      R P Γ (σ j) (dev (U.sub σ)) ∨ Alternative P Γ (σ j) (U.sub σ)

theorem gap (z : Tel P Z) (d : Supply P Z Γ σ) (h : ¬ Covered P Z Γ σ) :
    Gap P Z Γ σ := by
  induction z generalizing σ with
  | nil => exact (h (fun l => by cases l)).elim
  | @cons Z A s t n x j =>
    by_cases older : Covered P Z Γ (tail σ)
    · have a := mixedSorted t d.older older x n
      have no : ¬ (R P Γ (σ 0) (dev (A.sub (tail σ))) ∨ Alternative P Γ (σ 0) (A.sub (tail σ))) := by
        intro u
        apply h
        intro i T l
        cases l with
        | zero => rw [sub_ren]; exact u
        | succ l => rw [sub_ren]; exact older l
      refine ⟨0, _, .zero, ?_, ?_, ?_, ?_⟩
      · rw [sub_ren]; exact ⟨_, a⟩
      · rw [sub_ren]; exact fun y => no (.inl y)
      · rw [sub_ren]; exact fun y => no (.inr y)
      · intro i T l k
        cases l with
        | zero => cases k
        | succ l => rw [sub_ren]; exact older l
    · obtain ⟨i, T, l, u, w, v, r⟩ := j d.older older
      refine ⟨i+1, _, .succ l, ?_, ?_, ?_, ?_⟩
      · rw [sub_ren]; exact u
      · rw [sub_ren]; exact w
      · rw [sub_ren]; exact v
      · intro k Y m b
        cases m with
        | zero => cases b
        | succ g => rw [sub_ren]; exact r g (Nat.lt_of_succ_lt_succ b)

theorem Gap.late (g : Gap P Z Γ σ) (z : Tel P Z) (d : Supply P Z Γ σ) :
    Late P Z Γ σ := by
  obtain ⟨_, _, l, _, bad, _⟩ := g
  exact SupplyReturn.late z d (fun h => bad (h l))

theorem Gap.notCovered (g : Gap P Z Γ σ) : ¬ Covered P Z Γ σ := by
  obtain ⟨_, _, l, _, a, b, _⟩ := g
  intro h
  exact (h l).elim a b

/-- Even a convertible right chain is impossible if it has an R sort.
    An independently supplied typing at that chain is unnecessary. -/
theorem noChain (d : Supply P Z Γ σ) (l : Lookup Z i A)
    (h : ¬ Alternative P Γ (σ i) (A.sub σ)) (c : Conv (A.sub σ) X)
    (y : R P Γ X (sort s)) : ¬ Right X := by
  intro r
  obtain ⟨_, u, w⟩ := d.get l
  exact h ⟨_, _, c, r, y, .reduce rfl u (r.nf.down (w.trans c))⟩

end FrontierResearch.SupplyReturn
