import FrontierResearch.FreshAppliedApply

namespace FrontierResearch.FreshApplied
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p r s t : S}
  {A Y T U V f g b c a d m z w : Tm S} {σ : Nat → Tm S} {i j k l : Nat}

theorem substitute (w : Fresh P e) (d : R P Z m T) (h : Images P e Z Γ i σ) :
    Output P e Γ i (m.sub σ) (T.sub σ) := by
  induction d generalizing Γ i σ with
  | ax k => exact ⟨_, .same, h.valid.sorts k⟩
  | start => exact h.get .zero
  | wk _ _ t _ =>
    rw [sub_ren, sub_ren]
    exact t h.tail
  | prod _ _ rule t u =>
    have y := (t h).sort
    exact ⟨_, .same, .prod y (u (h.up y)).sort rule⟩
  | abs _ _ t u =>
    have y := (u h).sort
    obtain ⟨_, _, a, b, rule⟩ := Pair.form y
    obtain ⟨_, k, x⟩ := t (h.up a)
    exact ⟨_, .cod (Subject.sound a) k, .abs x (.prod a (k.sort w b) rule)⟩
  | app f _ t u =>
    obtain ⟨_, k, y⟩ := t h
    obtain ⟨_, l, x⟩ := u h
    rcases regular (Subject.sound f) with ⟨_, bad⟩ | ⟨_, g⟩
    · cases bad
    rw [sub_inst]
    exact applyType w (transport g h.ordinary) y x k l
  | conv e => cases e
  | reduce _ _ r t =>
    obtain ⟨_, k, y⟩ := t h
    obtain ⟨_, l, p⟩ := k.project (r.sub σ)
    exact ⟨_, l, .reduce rfl y p⟩

theorem ordinaryAt (y : R P Γ a T) (v : R P Γ A (sort s)) (c : Conv A T) :
    D P Γ a A := .conv rfl (Subject.sound y) (Subject.sound v) c.symm

theorem replace (w : Fresh P e) (v : Conv A (family e i)) (c : Conv A T)
    (y : R P Γ a T) (d : R P (A :: Γ) m U) :
    ∃ V, Red (U.inst a) V ∧ R P Γ (m.inst a) V := by
  obtain ⟨_, x⟩ := ProductHead.previous ((valid d).vars .zero)
  apply Output.finish (i := i) (e := e)
  apply substitute w d
  refine ⟨Barrier.one (ordinaryAt y x c), valid y, ?_⟩
  intro j T l
  rw [← inst]
  cases l with
  | zero => rw [inst_ren_succ]; exact ⟨_, .change v, .reduce rfl y ((bare e i).down (c.symm.trans v))⟩
  | succ g => rw [inst_ren_succ]; exact ⟨_, .same, (valid y).vars g⟩

theorem move (w : Fresh P e) (c : Conv A (family e i)) (k : Conv A Y)
    (x : R P Γ Y (sort s)) (d : R P (A :: Γ) m T) :
    ∃ U, Red T U ∧ R P (Y :: Γ) m U := by
  obtain ⟨_, a⟩ := ProductHead.previous ((valid d).vars .zero)
  have r := (bare e i).down (k.symm.trans c)
  have v : MapTo P .ordinary (A :: Γ) (Y :: Γ) var := by
    refine ⟨(valid (Subject.sound x)).extend (Subject.sound x), ?_⟩
    intro j T h
    rw [sub_id]
    cases h with
    | zero => exact ordinaryAt (.start x) (.wk a x) (Spines.convRen k _)
    | succ g => exact Subject.sound (.wk ((valid x).vars g) x)
  have z : Images P e (A :: Γ) (Y :: Γ) (i+1) var := by
    refine ⟨v, (valid x).extend x, ?_⟩
    intro j T h
    rw [sub_id]
    cases h with
    | zero => exact ⟨_, (Trace.change (P := P) (Γ := Γ) c).up x, .reduce rfl (.start x) (r.ren _)⟩
    | succ g => exact ⟨_, .same, .wk ((valid x).vars g) x⟩
  have g := (substitute w d z).finish
  rwa [sub_id, sub_id] at g

end FrontierResearch.FreshApplied
