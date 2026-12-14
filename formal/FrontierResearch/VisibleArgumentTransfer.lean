import FrontierResearch.VisibleArgumentTrace

namespace FrontierResearch.VisibleArgument
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {p s t : S} {T U m A g a b : Tm S}
  {σ : Nat → Tm S} {i j k l : Nat} {d : Tm S} {F : Nat → Tm S → Tm S → Prop}

def Output (P : Spec S) (F : Nat → Tm S → Tm S → Prop) (Γ : List (Tm S)) (m T : Tm S) :=
  ∃ U, Trace P F Γ T U ∧ R P Γ m U

structure Images (P : Spec S) (F : Nat → Tm S → Tm S → Prop)
    (Z Γ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  valid : Valid P .only Γ
  good : Good P Γ F
  get : ∀ {i A}, Lookup Z i A → Output P F Γ (σ i) (A.sub σ)

theorem Images.tail (h : Images P F (A :: Z) Γ σ) :
    Images P F Z Γ (NormalTelescope.tail σ) where
  valid := h.valid
  good := h.good
  get l := by
    have y := h.get (.succ l)
    rwa [sub_ren] at y

theorem Images.up (h : Images P F Z Γ σ) (x : R P Γ (A.sub σ) (sort s)) :
    Images P (Up F) (A :: Z) (A.sub σ :: Γ) (lift σ) where
  valid := h.valid.extend x
  good := Good.up h.good x
  get l := by
    cases l with
    | zero => rw [sub_ren_succ]; exact ⟨_, .same, .start x⟩
    | succ l =>
      obtain ⟨_, p, y⟩ := h.get l
      rw [sub_ren_succ]
      exact ⟨_, p.up x, .wk y x⟩

theorem Output.finish (h : Output P F Γ m T) : ∃ U, Red T U ∧ R P Γ m U := by
  obtain ⟨_, p, y⟩ := h
  obtain ⟨_, k, l⟩ := p.conv.join
  exact ⟨_, k, .reduce rfl y l⟩

theorem Output.sorted (h : Output P F Γ m (sort s)) : R P Γ m (sort s) := by
  obtain ⟨_, k, y⟩ := h.finish
  rwa [k.fromSort] at y

/-- No normality is needed for the substituted terms, the old
    declarations, or the body of the derivation. -/
theorem transfer (d : R P Z m T) (h : Images P F Z Γ σ) :
    Output P F Γ (m.sub σ) (T.sub σ) := by
  induction d generalizing Γ F σ with
  | ax g => exact ⟨_, .same, h.valid.sorts g⟩
  | start _ => exact h.get .zero
  | wk _ _ i _ =>
    rw [sub_ren, sub_ren]
    exact i h.tail
  | prod _ _ g i j =>
    have u := (i h).sorted
    exact ⟨_, .same, .prod u (j (h.up u)).sorted g⟩
  | abs _ _ i j =>
    have y := (j h).sorted
    obtain ⟨_, _, a, b, g⟩ := Pair.form y
    obtain ⟨_, p, t⟩ := i (h.up a)
    exact ⟨_, .cod (Subject.sound a) p, .abs t (.prod a (p.sorted (Good.up h.good a) b) g)⟩
  | app _ _ i j =>
    obtain ⟨_, k, t⟩ := i h
    obtain ⟨_, l, u⟩ := j h
    rw [sub_inst]
    exact Trace.apply h.good t u k l
  | reduce _ _ r i =>
    obtain ⟨_, k, y⟩ := i h
    obtain ⟨_, l, t⟩ := k.project (r.sub _)
    exact ⟨_, l, .reduce rfl y t⟩
  | conv u => cases u

end FrontierResearch.VisibleArgument
