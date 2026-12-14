import FrontierResearch.DependentTransportLoss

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

/-- Earliest specialized declaration lacking a sorted normal reduct.
    Work in the whole target even when the declaration is old. -/
inductive First (P : Spec S) (Γ : List (Tm S)) :
    List (Tm S) → (Nat → Tm S) → Prop where
  | here {Z : List (Tm S)} {A : Tm S} {σ : Nat → Tm S} :
      Complete P Z Γ (tail σ) → (¬ Reaches P Γ (A.sub (tail σ))) →
      Hit P Γ (tail σ) A → First P Γ (A :: Z) σ
  | earlier {Z : List (Tm S)} {A : Tm S} {σ : Nat → Tm S} :
      First P Γ Z (tail σ) → First P Γ (A :: Z) σ

theorem first (z : Tel P Z) (d : Supply P Z Γ σ) (h : ¬ Complete P Z Γ σ) :
    First P Γ Z σ := by
  induction z generalizing σ with
  | nil => exact (h (fun l => by cases l)).elim
  | @cons Z A s z n x j =>
    by_cases v : Complete P Z Γ (tail σ)
    · have q : ¬ Reaches P Γ (A.sub (tail σ)) := by
        intro y
        apply h
        intro i U l
        cases l with
        | zero => rw [sub_ren]; exact y
        | succ l => rw [sub_ren]; exact v l
      refine .here v q (Classical.byContradiction fun b => ?_)
      have u := normalize (Subject.sound x) ⟨d.older, v, d.older.ordinary z⟩ b
      obtain ⟨_, r, t, k⟩ := u.sorted
      exact q ⟨_, _, r, t, k⟩
    · exact .earlier (j d.older v)

theorem First.incomplete (h : First P Γ Z σ) : ¬ Complete P Z Γ σ := by
  induction h with
  | here _ n _ =>
    intro d
    have x := d .zero
    rw [sub_ren] at x
    exact n x
  | earlier _ j =>
    intro d
    apply j
    intro i U l
    have x := d (.succ l)
    rwa [sub_ren] at x

theorem First.notClear (h : First P Γ Z σ) : ¬ Clear P Γ Z σ := by
  induction h with
  | here _ _ g => intro v; cases v with | cons _ j => exact j g
  | earlier _ j => intro v; cases v with | cons o _ => exact j o

/-- Even if normalization fails in some unrelated call, the first
    bad declaration must be bad at this particular instance. -/
theorem firstLookup (h : First P Γ Z σ) :
    ∃ i T, Lookup Z i T ∧ (¬ Reaches P Γ (dev (T.sub σ))) ∧
      ∀ {j U}, Lookup Z j U → i < j → Reaches P Γ (U.sub σ) := by
  induction h with
  | here u n _ =>
    refine ⟨0, _, .zero, ?_, ?_⟩
    · rw [sub_ren]
      exact fun v => n (below v (.symm (.red (Par.id _).triangle.red)))
    · intro j U l r
      cases l with
      | zero => cases r
      | succ l => rw [sub_ren]; exact u l
  | earlier _ k =>
    obtain ⟨i, _, l, n, b⟩ := k
    refine ⟨i+1, _, .succ l, ?_, ?_⟩
    · rw [sub_ren]; exact n
    · intro j U l r
      cases l with
      | zero => cases r
      | succ l => rw [sub_ren]; exact b l (Nat.lt_of_succ_lt_succ r)


end FrontierResearch.DependentTransport
