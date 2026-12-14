import FrontierResearch.NormalTelescopeSupply

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}
open NormalReturn (arr arrRen)

open HeadCall (CanType)

def Good (P : Spec S) (lo : Nat) :=
  ∀ {Γ : List (Tm S)} {f L b A B s n}, lo < Γ.length → NF (app f (lam L b)) →
    R P Γ f (pi A B) → R P Γ (lam L b) A → R P Γ (pi A B) (sort s) →
    NF (pi A B) → Red (B.inst (lam L b)) n → NF n → ∃ t, R P Γ n (sort t)

theorem ofEP (d : EP P) (lo : Nat) : Good P lo := by
  intro Γ f L b A B s n _ _ _ a' h _ r _
  obtain ⟨_, y⟩ := codomain h
  have q := Subject.reduction (Subject.sound (instantiate y a')) r
  exact ⟨_, Repair.exactSort (Repair.drop (d _ _ _ q))⟩

/-- A restricted test. Only a closed normal lambda u is passed
    to the supplied open lambda, at the exact domain L. -/
def Test (P : Spec S) (e : S) :=
  ∀ {Γ L b u n}, R P [] L (sort e) → R P [] u L → NF L → NF u → (∃ A a, u = lam A a) →
    R P Γ (lam L b) (arr L (sort e)) → NF (lam L b) →
    Red (app (lam L b) u) n → NF n → ∃ t, R P Γ n (sort t)

theorem witness (r : Rules P e) {lo : Nat} (h : Good P lo) (hi : lo ≤ Γ.length)
    (l : R P [] L (sort e)) (y : R P [] m L) (nl : NF L) (nm : NF m)
    (x : R P Γ (lam L b) (arr L (sort e))) (v : NF (lam L b))
    (d : Red (app (lam L b) m) n) (w : NF n) : ∃ t, R P Γ n (sort t) := by
  let A := arr L (sort e)
  let B := app (var 0) m
  let H := pi A B
  have a : R P [] A (sort e) := .prod l (.wk (.ax r.ax) l) (r.rule _)
  have f : R P [A] (var 0) A := by
    have t := Has.start a
    rw [closedRen a] at t
    exact t
  have p : R P [] H (sort e) := .prod a (.app f (anywhere y (valid f))) (r.rule _)
  have nh : NF H := .pi (.pi nl .sort) (.app .var nm (by intro _ _ q; cases q))
  have j := anywhere p (valid x)
  have g : R P (H :: Γ) (var 0) H := by
    have u := Has.start j
    rw [closedRen p] at u
    exact u
  have t := Has.wk x j
  change R P _ _ (A.ren Nat.succ) at t
  rw [closedRen a] at t
  have q := d.ren Nat.succ
  rw [ren, closedRen y] at q
  have u : Red (B.inst (sh (lam L b))) (sh n) := by
    unfold B inst
    rw [sub, closed y]
    exact q
  have z : NF (app (var 0) (sh (lam L b))) :=
    .app .var (v.ren _) (by intro _ _ eq; cases eq)
  obtain ⟨s, srt⟩ := h (Γ := H :: Γ) (A := A) (B := B)
    (Nat.succ_le_succ hi) z g t (anywhere p (valid g)) nh u (w.ren _)
  have out := Thin.drop (valid x) srt (m := n) .refl
  rw [Thin.lower] at out
  exact ⟨s, out⟩

theorem toTest (r : Rules P e) (lo : Nat) (h : Good P lo) : Test P e := by
  intro Γ L b u n l y nl nm _ x v d w
  suffices ∀ j : Nat, lo ≤ Γ.length + j → ∃ t, R P Γ n (sort t) from
    this lo (Nat.le_add_left _ _)
  intro j
  induction j generalizing Γ b n with
  | zero => exact fun hi => witness r h hi l y nl nm x v d w
  | succ j i =>
    intro hi
    have z := (valid x).sorts r.ax
    have a := Has.wk x z
    have eq : (lam L b).ren Nat.succ = lam L (b.ren (under Nat.succ)) := by
      rw [ren, closedRen l]
    rw [eq, arrRen, closedRen l] at a
    have q := d.ren Nat.succ
    rw [ren, eq, closedRen y] at q
    have g := v.ren Nat.succ
    rw [eq] at g
    obtain ⟨s, srt⟩ := i a g q (w.ren _) (by simp; omega)
    have out := Thin.drop (valid x) srt (m := n) .refl
    rw [Thin.lower] at out
    exact ⟨s, out⟩

end FrontierResearch.NormalTelescope
