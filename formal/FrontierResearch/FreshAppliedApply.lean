import FrontierResearch.FreshAppliedTrace

namespace FrontierResearch.FreshApplied
open Tm Regular
open Uniqueness (piParts)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p r s t : S}
  {A B T U V W f g b c a d m z w : Tm S} {σ : Nat → Tm S} {i j k l : Nat}

theorem atResult (w : Fresh P e) (g : Conv (pi A B) (family e i))
    (d : D P Γ (pi A B) (sort p)) (b₀ : good P e Γ b) :
    Trace P e Γ i (B.inst b) (app (var i) (app b (sort e))) := by
  obtain ⟨a, y⟩ := piParts g
  have u := initial (B := B) b₀
  obtain ⟨_, h⟩ := altered w d b₀ a
  rw [← fillInst] at u h
  have j : D P Γ (app b (sort e)) (sort e) := .app (B := sort e) b₀ ((valid b₀).sorts w.ax)
  exact .stop u h (fillMark y) j (convSub y (single b))

theorem applyType (w : Fresh P e) (p : D P Γ (pi A B) (sort s))
    (g : R P Γ f U) (y : R P Γ a V)
    (u : Trace P e Γ i (pi A B) U) (t : Trace P e Γ i A V) :
    ∃ W, Trace P e Γ i (B.inst a) W ∧ R P Γ (app f a) W := by
  generalize eq : pi A B = m at u
  cases u with
  | same =>
    cases eq
    exact ⟨_, .same, NormalTelescope.applyConv g y t.conv.symm⟩
  | cod d z =>
    cases eq
    have j := Has.conv rfl (Subject.sound y) d t.conv.symm
    exact ⟨_, z.move (Barrier.one j) (j := i) rfl, NormalTelescope.applyConv g y t.conv.symm⟩
  | stop _ _ _ _ c =>
    cases eq
    obtain ⟨_, r, l⟩ := c.join
    obtain ⟨_, _, rfl, _⟩ := r.pi_inv
    obtain ⟨_, h⟩ := head l
    cases h
  | change c =>
    subst m
    have v := t.conv.symm.trans (piParts c).1
    have x := atArrow w ⟨_, y⟩ (.conv rfl (Subject.sound y)
      (Subject.sound (arrowSorted w (valid y))) v)
    exact ⟨_, atResult w c p (Subject.sound x), .app (B := result e i) g x⟩

def Output (P : Spec S) (e : S) (Γ : List (Tm S)) (i : Nat) (m T : Tm S) :=
  ∃ V, Trace P e Γ i T V ∧ R P Γ m V

theorem Output.finish (h : Output P e Γ i m T) : ∃ V, Red T V ∧ R P Γ m V := by
  obtain ⟨_, k, y⟩ := h
  obtain ⟨_, g, j⟩ := k.conv.join
  exact ⟨_, g, .reduce rfl y j⟩

theorem Output.sort (h : Output P e Γ i m (sort s)) : R P Γ m (sort s) := by
  obtain ⟨_, k, y⟩ := h.finish
  rwa [k.fromSort] at y

structure Images (P : Spec S) (e : S) (Z Γ : List (Tm S)) (i : Nat) (σ : Nat → Tm S) : Prop where
  ordinary : MapTo P .ordinary Z Γ σ
  valid : Valid P .only Γ
  get : ∀ {j A}, Lookup Z j A → Output P e Γ i (σ j) (A.sub σ)

theorem Images.tail (h : Images P e (A :: Z) Γ i σ) :
    Images P e Z Γ i (NormalTelescope.tail σ) where
  ordinary := Regular.tail h.ordinary
  valid := h.valid
  get l := by
    have v := h.get (.succ l)
    rwa [sub_ren] at v

theorem Images.up (h : Images P e Z Γ i σ) (x : R P Γ (A.sub σ) (sort s)) :
    Images P e (A :: Z) (A.sub σ :: Γ) (i+1) (lift σ) where
  ordinary := extend h.ordinary (Subject.sound x)
  valid := h.valid.extend x
  get l := by
    cases l with
    | zero => rw [sub_ren_succ]; exact ⟨_, .same, .start x⟩
    | succ l =>
      obtain ⟨_, t, y⟩ := h.get l
      rw [sub_ren_succ]
      exact ⟨_, t.up x, .wk y x⟩

end FrontierResearch.FreshApplied
