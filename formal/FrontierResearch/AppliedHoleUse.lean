import FrontierResearch.AppliedHoleApply

namespace FrontierResearch.AppliedHole
open Tm Regular
open ContextStep (sh)
open Loop (Term s)
open Delay (P)
variable {Γ Z : List Term} {A Y T U f g b c a d m t r p u v : Term} {σ : Nat → Term}
  {i j k l : Nat}

variable {o : Term}

theorem substitute (d : R P Z m T) (h : Images Z Γ i o σ) :
    Output Γ i o (m.sub σ) (T.sub σ) := by
  induction d generalizing Γ i o σ with
  | ax => exact ⟨_, .same, (valid h.ready.point).sorts trivial⟩
  | start => exact h.get .zero
  | wk _ _ t _ =>
    rw [sub_ren, sub_ren]
    exact t h.tail
  | prod _ _ _ t u =>
    have y := (t h).sort
    exact ⟨_, .same, .prod y (u (h.up y)).sort trivial⟩
  | abs _ _ t u =>
    have y := (u h).sort
    obtain ⟨_, _, a, b, rule⟩ := Pair.form y
    obtain ⟨_, k, x⟩ := t (h.up a)
    exact ⟨_, .cod (Subject.sound a) k, .abs x (.prod a (k.sort (h.ready.up a) b) rule)⟩
  | app f _ t u =>
    obtain ⟨_, k, y⟩ := t h
    obtain ⟨_, l, x⟩ := u h
    have w := transport (sorted (Subject.sound f)) h.ordinary
    rw [sub_inst]
    exact applyType h.ready w y x k l
  | conv e => cases e
  | reduce _ _ r t =>
    obtain ⟨_, k, y⟩ := t h
    obtain ⟨_, l, p⟩ := k.project (Subject.sound h.ready.point) (r.sub σ)
    exact ⟨_, l, .reduce rfl y p⟩

theorem ordinaryAt (y : R P Γ a T) (v : R P Γ A s) (c : Conv A T) :
    D P Γ a A := .conv rfl (Subject.sound y) (Subject.sound v) c.symm

theorem replace (w : Ready Γ i o) (y : R P Γ a (family i o)) (c : Conv A (family i o))
    (d : R P (A :: Γ) m T) : ∃ U, Red (T.inst a) U ∧ R P Γ (m.inst a) U := by
  obtain ⟨_, x⟩ := ProductHead.previous ((valid d).vars .zero)
  apply Output.finish (i := i) (o := o)
  apply substitute d
  refine ⟨Barrier.one (ordinaryAt y x c), w, ?_⟩
  intro j T l
  rw [← inst]
  cases l with
  | zero => rw [inst_ren_succ]; exact ⟨_, .change c, y⟩
  | succ g => rw [inst_ren_succ]; exact ⟨_, .same, (valid y).vars g⟩

theorem move (w : Ready Γ i o) (x : R P Γ Y s)
    (c : Conv A (family i o)) (r : Red Y (family i o)) (d : R P (A :: Γ) m T) :
    ∃ U, Red T U ∧ R P (Y :: Γ) m U := by
  obtain ⟨_, a⟩ := ProductHead.previous ((valid d).vars .zero)
  have v : MapTo P .ordinary (A :: Γ) (Y :: Γ) var := by
    refine ⟨(valid (Subject.sound x)).extend (Subject.sound x), ?_⟩
    intro j T h
    rw [sub_id]
    cases h with
    | zero => exact ordinaryAt (.start x) (.wk a x) (Spines.convRen (c.trans (.symm (.red r))) _)
    | succ g => exact Subject.sound (.wk ((valid x).vars g) x)
  have z : Images (A :: Γ) (Y :: Γ) (i+1) (sh o) var := by
    refine ⟨v, w.up x, ?_⟩
    intro j T h
    rw [sub_id]
    cases h with
    | zero => exact ⟨_, (Trace.change (Γ := Γ) c).up x, .reduce rfl (.start x) (r.ren _)⟩
    | succ g => exact ⟨_, .same, .wk ((valid x).vars g) x⟩
  have g := (substitute d z).finish
  rwa [sub_id, sub_id] at g

end FrontierResearch.AppliedHole
