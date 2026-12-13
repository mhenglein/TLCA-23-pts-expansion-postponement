import FrontierResearch.ExtraArgument.Early.Template

namespace FrontierResearch.ExtraArgument.Early
open Tm Regular
open PairWitness (up)
open HeadCall (CanType)
open Delay (P)
open Literal (Means Env table)

structure Frame where
  A : Raw
  B : Raw
  x : Raw
  y : Raw

namespace Frame
variable {Γ : List Raw} {F : Frame} {f Z : Raw}
def ctx (F : Frame) (Γ : List Raw) := F.B :: F.A :: Γ
def ty (F : Frame) (Z : Raw) := pi F.A (pi F.B Z)
def wrap (F : Frame) (f : Raw) :=
  lam F.A (lam F.B (app (app (up (up f)) F.x) F.y))
def iter (F : Frame) (f : Raw) : Nat → Raw
  | 0 => f
  | n+1 => F.wrap (F.iter f n)
def rep (F : Frame) : Nat → Raw
  | 0 => F.y
  | 1 => F.x
  | i+2 => var (i+2)
def power (F : Frame) : Nat → Nat → Raw
  | 0 => var
  | n+1 => fun i => (F.power n i).sub F.rep

theorem next (F : Frame) (n i : Nat) :
    F.power (n+1) i = (F.rep i).sub (F.power n) := by
  induction n with
  | zero => exact (sub_id _).symm
  | succ n ih =>
    change (F.power (n+1) i).sub F.rep = _
    rw [ih, sub_sub]
    rfl

theorem fixed (F : Frame) (n i : Nat) : F.power n (i+2) = var (i+2) := by
  induction n with
  | zero => rfl
  | succ n ih => change (F.power n (i+2)).sub F.rep = _; rw [ih]; rfl


private theorem put (F : Frame) (Z : Raw) :
    cod ((Z.ren (under (under Nat.succ))).ren (under (under Nat.succ))) F.x F.y = Z.sub F.rep := by
  unfold cod inst
  rw [ren_ren, sub_ren, sub_sub]
  congr 1
  funext i
  cases i with
  | zero => rfl
  | succ i =>
    cases i with
    | zero => exact inst_ren_succ _ _
    | succ => rfl

/-- The dummy function tests only the two dependent argument positions. -/
def Ready (F : Frame) (Γ : List Raw) :=
  R P Γ (F.wrap (lam F.A (lam F.B star))) (F.ty star)

theorem Ready.domains (r : F.Ready Γ) : R P Γ F.A star ∧ R P (F.A :: Γ) F.B star := by
  obtain ⟨_, _, _, t, u⟩ := Repair.generation r
  obtain ⟨_, _, a, _, _⟩ := Pair.form u
  obtain ⟨_, _, _, _, w⟩ := Repair.generation t
  obtain ⟨_, _, b, _, _⟩ := Pair.form w
  exact ⟨a,b⟩

theorem Ready.valid (r : F.Ready Γ) : Valid P .only (F.ctx Γ) :=
  (Regular.valid r.domains.2).extend r.domains.2

private theorem Ready.body (r : F.Ready Γ) (t : R P Γ f (F.ty Z)) :
    R P (F.ctx Γ) (app (app (up (up f)) F.x) F.y) (Z.sub F.rep) := by
  obtain ⟨_, _, _, u, _⟩ := Repair.generation r
  obtain ⟨_, _, _, v, _⟩ := Repair.generation u
  obtain ⟨_, _, w, y, _⟩ := Pair.appInv v
  obtain ⟨_, _, z, x, red⟩ := Pair.appInv w
  obtain ⟨_, _, l, b, _⟩ := Repair.generation z
  obtain ⟨_, _, e, _, _⟩ := Repair.generation b
  have p := (Red.pi .refl e).trans l
  obtain ⟨_, _, eq, a, c⟩ := p.pi_inv
  cases eq
  have q := Has.wk (Has.wk t r.domains.1) r.domains.2
  have q' := Has.app (Has.reduce rfl q (.pi a .refl)) x
  obtain ⟨_, _, eq, k, _⟩ := ((c.sub (single F.x)).trans red).pi_inv
  cases eq
  rw [← put]
  exact .app (.reduce rfl q' (.pi k .refl)) y

theorem iterate {φ : Env} {z : Code} (r : F.Ready Γ) (seed : R P Γ f (F.ty (Literal.read φ z)))
    (template : Works φ [] z) (supply : ∀ n, Supply (F.ctx Γ) (F.power n)) (n : Nat) :
    R P Γ (F.iter f n) (F.ty (subst φ (F.power n) z)) := by
  induction n with
  | zero => rw [subst, power, sub_id]; exact seed
  | succ n ih =>
    have body := r.body ih
    rw [subst, sub_sub] at body
    have p : R P (F.ctx Γ) _ (subst φ (F.power (n+1)) z) := body
    have d := sortedOf p
    have h := atSort d (template ⟨r.valid, supply _, by intro i T l; cases l⟩ d)
    have b := Has.prod (u := ()) r.domains.2 h trivial
    exact .abs (.abs p b) (.prod (u := ()) r.domains.1 b trivial)

end Frame
end FrontierResearch.ExtraArgument.Early
