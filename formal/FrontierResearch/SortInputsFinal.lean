import FrontierResearch.SortInputsExample

namespace FrontierResearch.SortInputs
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalTelescope (Rules)
open NormalReturn (arr)
open LambdaInput (Cofinal)
open Delay (advance)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e s t : S}
  {A B L f g b c a d n z w : Tm S} {i j lo : Nat} {k : Nat → Bool}

open LambdaInput (AtLambda Conflict Gone)
open ClosedReturn (Data)
open SupplyReturn (Reaches)

theorem rightNormal (h : Data P e L b a) (u : Admits a L) :
    Reaches P [] (app (lam L b) a) := by
  obtain ⟨_, r, v, x⟩ := u.normal h.parts.1 h.domain h.parts.2.2
    h.parts.2.1 h.right h.input (.red .refl)
  exact ⟨_, _, .trans .beta r, v, x⟩

theorem leftNormal (r : Rules P e) (h : Data P e L b a)
    (u : Admits (lam L b) (arr L (sort e))) : Reaches P [] (app (lam L b) a) := by
  have y := h.arrow r
  have x : R P [arr L (sort e)] (app (var 0) (sh a)) (sort e) :=
    .app (B := sort e) (.start y) (.wk h.input y)
  have n : NF (app (var 0) (sh a)) := .app .var (h.right.ren _) (by intro _ _ g; cases g)
  obtain ⟨_, t, v, w⟩ := u.normal (.pi h.parts.1 .sort) y x n h.left h.fn
    (.red .refl)
  change Red (app (lam L b) ((sh a).inst (lam L b))) _ at t
  rw [inst_ren_succ] at t
  exact ⟨_, _, t, v, w⟩

theorem restrictCall (r : Rules P e) (d : Data P e L b a) (j : Nat)
    (k : ClosedReturn.Lost P [] (advance j (ClosedReturn.test e L (lam L b) a))) :
    ¬ Admits (lam L b) (arr L (sort e)) ∧ ¬ Admits a L := by
  have g : ¬ Reaches P [] (app (lam L b) a) := by
    intro h
    have w := (ClosedReturn.cofinal h).back (ClosedReturn.reveal e L (lam L b) a)
    exact TwoActual.noSort.mp k (w (Budget.later (Nat.zero_le j) _))
  exact ⟨fun h => g (leftNormal r d h), fun h => g (rightNormal d h)⟩

def Remaining (P : Spec S) (lo : Nat) :=
  ∃ Γ f L u A B s N, lo < (Γ : List (Tm S)).length ∧ NF (app f (lam L u)) ∧
    R P Γ f (pi A B) ∧ R P Γ (lam L u) A ∧ R P Γ (pi A B) (sort s) ∧
    Cofinal P Γ (pi A B) ∧ Red (B.inst (lam L u)) N ∧ NF N ∧
    (∀ t, ¬ R P Γ N (sort t)) ∧ ¬ NormalReturn.Ready (lam L u) ∧
    ¬ Admits (lam L u) A ∧
    (u = var 0 → ¬ LastCall.Chain L ∧ ∀ i, ¬ Whole i L)

theorem restrict (P : Spec S) (lo : Nat) : AtLambda P lo ↔ Remaining P lo := by
  constructor
  · rintro ⟨Γ, f, L, u, A, B, s, N, hi, vf, x, y, z, c, r, h, no⟩
    have v : NF (lam L u) := by cases vf; assumption
    have miss : ¬ Cofinal P Γ (B.inst (lam L u)) := by
      intro g
      obtain ⟨_, _, t, d⟩ := g r
      cases h.frozen t
      exact no _ d
    refine ⟨Γ, f, L, u, A, B, s, N, hi, vf, x, y, z, c, r, h, no, ?_, ?_, ?_⟩
    · exact fun t => miss (NormalReturn.cofinal y v t c)
    · exact fun t => miss (t.retain y v (.red .refl) c)
    · rintro rfl
      exact ⟨fun t => miss (LastCall.identity t y c), fun _ t =>
        miss (identity t (by cases v; assumption) y c)⟩
  · rintro ⟨_, _, _, _, _, _, _, _, hi, vf, x, y, z, c, r, h, no, _⟩
    exact ⟨_, _, _, _, _, _, _, _, hi, vf, x, y, z, c, r, h, no⟩

theorem criterion (P : Spec S) (lo : Nat) :
    ¬ EP P ↔ Conflict P lo ∨ Gone P lo ∨ Remaining P lo := by
  rw [LambdaInput.criterion P lo, restrict P lo]

theorem functional (h : Uniqueness.Functional P) (lo : Nat) :
    ¬ EP P ↔ Gone P lo ∨ Remaining P lo := by
  rw [LambdaInput.functional h lo, restrict P lo]

end FrontierResearch.SortInputs
