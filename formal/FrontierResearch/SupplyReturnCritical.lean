import FrontierResearch.SupplyReturnPeel

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Blocks)

/-- A product genuinely using its binder, reached by following
    only product domains and codomains, never below a neutral head. -/
inductive Dependent : Tm S → Prop where
  | here {A B : Tm S} : (∀ C, B ≠ sh C) → Dependent (pi A B)
  | left {A B : Tm S} : Dependent A → Dependent (pi A B)
  | right {A B : Tm S} : Dependent B → Dependent (pi A B)

theorem Simple.mono (h : Simple i T) (l : i ≤ j) : Simple j T := by
  induction l with
  | refl => exact h
  | step _ t => exact t.raise

theorem splitType (v : NF T) : (∃ i, Simple i T) ∨ Dependent T := by
  induction v with
  | @pi A B _ _ a b =>
    by_cases h : ∃ C, B = sh C
    · obtain ⟨C, rfl⟩ := h
      rcases a with ⟨i, u⟩ | u
      · rcases b with ⟨j, w⟩ | w
        · have y := w.ren Nat.pred
          unfold sh at y
          rw [Thin.lower] at y
          exact .inl ⟨max i j + 1, .arrow (u.mono (Nat.le_max_left _ _))
            (y.mono (Nat.le.step (Nat.le_max_right _ _)))⟩
        · exact .inr (.right w)
      · exact .inr (.left u)
    · exact .inr (.here fun C eq => h ⟨C, eq⟩)
  | var => exact .inl ⟨0, .leaf .var (by intro _ _ r; cases NF.var.frozen r)⟩
  | sort => exact .inl ⟨0, .leaf .sort (by intro _ _ r; cases NF.sort.frozen r)⟩
  | lam x y _ _ =>
    exact .inl ⟨0, .leaf (.lam x y) (by intro _ _ r; cases (NF.lam x y).frozen r)⟩
  | app x y z _ _ =>
    exact .inl ⟨0, .leaf (.app x y z) (by intro _ _ r; cases (NF.app x y z).frozen r)⟩

theorem oldest (z : Tel P Z) (g : Lookup Z i A) (l : i+1 = Z.length) :
    ∃ s, R P [] A (sort s) := by
  induction g with
  | @zero _ Γ =>
    cases z with
    | cons _ _ x =>
      cases Γ with
      | nil => rw [NormalTelescope.closedRen x]; exact ⟨_, x⟩
      | cons => simp at l
  | succ _ j =>
    cases z with
    | cons t _ _ =>
      obtain ⟨_, x⟩ := j t (Nat.succ.inj l)
      rw [NormalTelescope.closedRen x]
      exact ⟨_, x⟩

/-- In a two-block problem this is a closed parameter. Record the
    exact assignment already in the empty context. -/
def Critical (P : Spec S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) :=
  ∃ i L B b s, Lookup Z i (pi L B) ∧ i+1 = Z.length ∧ Γ.length ≤ i ∧
    σ i = lam L b ∧ NF (pi L B) ∧ R P [] (pi L B) (sort s) ∧
    R P [] (lam L b) (pi L B) ∧ ¬ Allowed (lam L b) (pi L B) ∧ Dependent (pi L B)

theorem ground (z : Tel P Z) (d : Blocks P Z Γ σ) (g : Lookup Z i A)
    (l : Γ.length ≤ i) (b : i+1 = Z.length) : R P [] (σ i) A := by
  induction d generalizing i A with
  | base g' =>
    obtain ⟨_, u, c⟩ := g'.get g
    obtain ⟨_, x⟩ := oldest z g b
    rw [NormalTelescope.closed x] at c
    exact .reduce rfl u ((z.normalLookup g).down c)
  | more _ _ _ j =>
    cases g with
    | zero => cases l
    | succ g =>
      cases z with
      | cons t _ _ =>
        obtain ⟨_, v⟩ := oldest t g (Nat.succ.inj b)
        have y := j t g (Nat.le_of_succ_le_succ l) (Nat.succ.inj b)
        rw [lift, NormalTelescope.closedRen y, NormalTelescope.closedRen v]
        exact y

theorem firstOrCritical (z : Tel P Z) (d : Blocks P Z Γ σ) :
    First Z σ ∨ Critical P Z Γ σ := by
  apply Classical.or_iff_not_imp_right.mpr
  intro no i A l b
  have h := (RequestSupport.lookup l (Nat.le_refl _)).1
  rcases Nat.lt_or_ge i Γ.length with g | g
  · rw [d.fixed g]
    exact .nonLam (by intro _ _ eq; cases eq) _
  obtain ⟨s, x⟩ := oldest z l b
  rw [NormalTelescope.closed x]
  have v := z.normalLookup l
  have a := ground z d l g b
  apply Classical.byContradiction
  intro loss
  have lamEq : ∃ L w, σ i = lam L w := by
    apply Classical.byContradiction
    exact fun n => loss (.nonLam (a := σ i) (by intro _ _ eq; exact n ⟨_, _, eq⟩) _)
  obtain ⟨L, w, e⟩ := lamEq
  have n := d.supply.nf i h
  rw [e] at n a loss
  obtain ⟨_, _, t, _⟩ := Repair.generation a
  obtain ⟨_, _, rfl, u, _⟩ := t.pi_inv
  cases n with
  | lam n _ =>
    cases n.frozen u
    rcases splitType v with p | p
    · exact loss ⟨_, .red .refl, .inr (.inr p)⟩
    · exact no ⟨_, _, _, _, _, l, b, g, e, v, x, a, loss, p⟩

end FrontierResearch.SupplyReturn
