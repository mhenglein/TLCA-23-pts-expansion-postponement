import FrontierResearch.SortInputsEnd

namespace FrontierResearch.SortInputs
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
open NormalReturn (call arr arrRen notLambda)
open Demand (Uses)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p t : S}
  {A B L Y T U f g b a d m n w : Tm S} {τ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}
  {k l : Nat → Bool}

/-- The exceptional first call can return an arbitrary inhabitant
    of the indicated telescope. The remaining bound comes from its type. -/
inductive Fits : Tm S → Tm S → Prop where
  | row {f T i : _} : Bound i f → Row i T → Fits f T
  | first {L b T i : _} : NF L → (¬ Uses 0 b) → Whole i T →
      Fits (lam L b) (arr L T)

theorem Fits.up (h : Fits f T) : Fits (sh f) (sh T) := by
  cases h with
  | row b v => exact .row (b.ren _) (v.ren _)
  | first n u w =>
    unfold sh
    rw [arrRen]
    refine .first (n.ren _) ?_ w.up
    intro h
    obtain ⟨_|i, e, j⟩ := Demand.fromRen h
    · exact u j
    · cases e

theorem Fits.red (h : Fits f T) (k : Red T U) : Fits f U := by
  cases h with
  | row b v => exact .row b (v.red k)
  | @first L b T i n u w =>
    obtain ⟨_, _, rfl, l, r⟩ := k.pi_inv
    cases n.frozen l
    have p := r.ren Nat.pred
    rw [Thin.lower] at p
    have j := (w.red p)
    have v := Thin.through (ρ := (fun i => Nat.succ (Nat.pred i))) (τ := id) r (by
      rw [ren_ren, ren_ren]; rfl)
    rw [Spines.renId] at v
    have m := Fits.first n u j
    rw [arr, ren_ren, v] at m
    exact m

theorem Fits.left (h : Fits f T) : NonLam f ∨
    (∃ p i B L b, f = lam L b ∧ T = pi (sort p) B ∧ Bound i b ∧ Row i B) ∨
    (∃ i L b Y, f = lam L b ∧ T = arr L Y ∧ NF L ∧ ¬ Uses 0 b ∧ Whole i Y) := by
  cases h with
  | row d w =>
    cases d with
    | stop g => exact .inl g
    | more u => cases w with | step y => exact .inr (.inl ⟨_, _, _, _, _, rfl, rfl, u, y⟩)
  | first n g y => exact .inr (.inr ⟨_, _, _, _, rfl, rfl, n, g, y⟩)

theorem Fits.still (n : NonLam f) (T : Tm S) : Fits f T := .row (.stop n) .done

theorem firstCall (x : R P Γ (lam A b) (arr A T)) (y : R P Γ a A) :
    R P Γ (b.inst a) T := by
  obtain ⟨_, _, k, u, _⟩ := Repair.generation x
  obtain ⟨_, _, eq, _, d⟩ := k.pi_inv
  cases eq
  have g := d.sub (Tm.single a)
  rw [← inst, ← inst, inst_ren_succ] at g
  exact .reduce rfl (instantiate u y) g

theorem follow (u : Fits f (pi A B)) (x : R P Γ f (pi A B)) (y : R P Γ a A) :
    ∃ T, End (B.inst a) T ∧ R P Γ (call true f a) T ∧ Fits (call true f a) T := by
  rcases u.left with n | ⟨_, _, _, _, _, rfl, e, g, w⟩ | ⟨_, _, _, _, rfl, e, _, _, v⟩
  · rw [LastCall.plain n]
    exact ⟨_, .same, .app x y, .still (by intro _ _ eq; cases eq) _⟩
  · cases e
    obtain ⟨_, j, k⟩ := fireSort x y
    have na : NonLam a := notLambda (fun t => by cases t.fromSort) (Subject.sound y)
    exact ⟨_, j, k, .row (g.inst na) ((w.sub _).red j.red)⟩
  · cases e
    have h := firstCall x y
    rw [inst_ren_succ]
    exact ⟨_, .same, h, .row (v.bound (Subject.sound h) (.red .refl)) v.row⟩

end FrontierResearch.SortInputs
