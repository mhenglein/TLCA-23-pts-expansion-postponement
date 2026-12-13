import FrontierResearch.DirectDemand
import FrontierResearch.Certify

namespace FrontierResearch.DemandTest
open Tm Regular Demand DirectDemand TwinStream
open Loop (Term s arr)
open Delay (P)

/-- The chosen call is under two lambdas and a product. -/
def base := arr s s
def arg := lam base (lam s (app (var 1) s))
def target := pi (arr (arr base (arr s s)) s) (app (var 0) arg)
def first := app (lam s target) s

theorem nested : R P [] first s ∧ Next base first ∧ Acc Next first := by
  have d : R P [] first s := Certify.certificate (k := 22) rfl
  refine ⟨d, ⟨arr (arr base (arr s s)) s, app (var 0) arg, ?_, ?_⟩, accessible (Subject.sound d)⟩
  · exact (show Head first target from .cons .root .nil)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl,Or.inr (Or.inl rfl)⟩))

/-- X:★, u:X → ★ → ★. A neutral annotation X need not expose a product
    when the variable h is an argument of u. -/
def dom := arr (var 0) (arr s s)
def f := lam (var 1) (app (app (var 1) (var 0)) s)
def idX : Term := lam (var 0) (var 0)
def wrapped := lam (var 0) (app (app (lam (var 1) (var 0)) (var 0)) s)
def exposed := lam (var 0) (app (var 0) s)

theorem source :
    R P [dom,s] f (arr (var 1) s) ∧ R P [s] idX (arr (var 0) (var 0)) ∧
    f.inst idX = wrapped ∧ ¬ HeadFrame.Ready (var 0 : Term) := by
  have g : R P [] s s := .ax trivial
  have d : R P [s] dom s := by
    apply Certify.sound (k := 10) (valid (Has.start g))
    rfl
  refine ⟨Certify.sound (k := 15) (valid (Has.start d)) rfl,
    Certify.sound (k := 10) (valid (Has.start g)) rfl, rfl, ?_⟩
  rintro ⟨_,_,h⟩
  cases h with
  | cons t _ => cases t

/-- Untyped simultaneous substitution preserves the record even here.
    An extra step in the body then creates a direct call. -/
theorem boundary :
    Safe wrapped ∧ Red wrapped exposed ∧ ¬ Safe exposed ∧
    ∀ T, ¬ D P [s] idX dom ∧ ¬ D P [s] wrapped T := by
  obtain ⟨g,d,e,k⟩ := source
  have w := (record (Subject.sound g)).inst (record (Subject.sound d))
  rw [e] at w
  have n : ¬ Safe exposed := by
    intro h
    cases h with
    | idle _ _ a => exact a (Or.inl rfl)
    | live _ _ t _ => exact k ⟨_,_,t⟩
  have r : Red wrapped exposed := .lam .refl (.app .beta .refl)
  have bad : ∀ T, ¬ D P [s] wrapped T :=
    fun _ h => n (record (Subject.reduction h r))
  refine ⟨w,r,n,fun t => ⟨fun h => ?_,bad t⟩⟩
  have a := instantiate (Subject.sound g) h
  rw [e] at a
  exact bad _ a

/-- The indexed loop has head paths to products with an identity
    binder. Following that binder without a call can continue forever. -/
def C : Nat → Term
  | 0 => Loop.lemmaH
  | i+1 => Loop.step (C i)
def H : Nat → Term
  | 0 => Loop.proofH
  | i+1 => Loop.plus (H i)
def W (i : Nat) := Loop.call (C i) (H i)

private theorem left (i : Nat) (p h : Term) :
    Head (app (app (C i) p) h) (app (app h Loop.omega) (Loop.plus h)) := by
  induction i generalizing p with
  | zero => exact .cons (.left .root) (.cons .root .nil)
  | succ i ih =>
    refine .cons (.left .root) ?_
    change Head (app (app (((C i).ren Nat.succ).inst p) _) h) _
    rw [inst_ren_succ]
    exact ih _

private theorem right (i : Nat) (x y c : Term) :
    Head (app (app (app (H i) x) y) c) (app Loop.F (Loop.call c y)) := by
  induction i generalizing x with
  | zero =>
    refine .cons (.left (.left .root)) (.cons (.left .root) (.cons .root ?_))
    change Head (app Loop.F (app (app (app c Loop.delta) ((y.ren Nat.succ).inst c)) (Loop.step c))) _
    rw [inst_ren_succ]
    exact .nil
  | succ i ih =>
    refine .cons (.left (.left .root)) ?_
    change Head (app (app (app (((H i).ren Nat.succ).inst x) _) y) c) _
    rw [inst_ren_succ]
    exact ih _

theorem loop : R P [] (W 0) s ∧ Acc Next (W 0) ∧
    ∀ i, Head (W i) (Loop.frame (W (i+1))) := by
  refine ⟨Certify.typed, accessible (Subject.sound Certify.typed), ?_⟩
  intro i
  refine ((left i Loop.delta (H i)).left (Loop.step (C i))).trans ?_
  refine (right i Loop.omega (Loop.plus (H i)) (Loop.step (C i))).trans ?_
  refine .cons .root ?_
  change Head ((Loop.frame (var 0)).inst (W (i+1))) _
  simp only [Loop.frame, Loop.pow, arr, inst, sub, sub_ren_succ]
  exact .nil

/-- Keep every shift in the displayed annotation. Without the
    direct-call test these literal occurrences give an infinite path. -/
def visits (i : Nat) := (W i).ren (fun j => j+i)

theorem identities : R P [] (visits 0) s ∧ Acc Next (visits 0) ∧
    ∀ i, ∃ A, Head (visits i) (pi A (app (var 0) (lam (visits (i+1)) (var 0)))) := by
  have z : visits 0 = W 0 := Spines.renId _
  rw [z]
  refine ⟨loop.1,loop.2.1,fun i => ?_⟩
  have p := (loop.2.2 i).ren (fun j => j+i)
  unfold Loop.frame at p
  simp only [ren, ren_ren] at p
  exact ⟨_,p⟩

end FrontierResearch.DemandTest
