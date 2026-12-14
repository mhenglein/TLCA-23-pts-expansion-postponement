import FrontierResearch.RigidPrefixIntrusion

namespace FrontierResearch.RigidPrefix
open Tm Regular
open ResidualCall (Source Site)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e q s t : S} {A L X Y V : Tm S}
  {u v a b c d f g h m n r w x y z : Tm S} {σ : Nat → Tm S} {i j k l : Nat} {H : Source S}

/-- A genuine rise somewhere on a specified reduction interval.
    The selected argument is used inside a charged annotation. -/
def Internal (P : Spec S) (k : Nat) (m n : Tm S) :=
  ∃ X Y H, Red m X ∧ Site H X Y ∧ Red Y n ∧ weight P k X < weight P k Y ∧
    ¬ Covered P (k+H.ctx.length) H.arg ∧
    ∃ j, 0 < j ∧ Visit P (k+H.ctx.length) (single H.arg) 0 H.body j

theorem internal (g : Red m n) (d : weight P k m < weight P k n) : Internal P k m n := by
  obtain ⟨_, _, _, r, h, t, u, v⟩ :=
    DomainDescent.cut (Q := fun z => weight P k z ≤ weight P k m) g (Nat.le_refl _) (by omega)
  exact ⟨_, _, _, r, h, t, by omega, riseSite h (by omega)⟩

def External (P : Spec S) (k l : Nat) (σ : Nat → Tm S) (A : Tm S) :=
  weight P k A < weight P l (A.sub σ) ∧ ¬ Accept P l (A.sub σ) ∧
    ∃ i j, i < k ∧ Visit P l σ i A j ∧ ¬ Covered P l (σ i)

theorem cause (r : Red A X) (s : Site H X Y) (h : ¬ Fits P k X Y)
    (g : Fixes (k+H.ctx.length) l σ) (t : Red (H.ann.sub σ) L)
    (x : Refusal P l Γ L a V) (d : weight P k A ≤ weight P l L) :
    Internal P k A X ∨ External P (k+H.ctx.length) l σ H.ann ∨ Internal P l (H.ann.sub σ) L := by
  have z : ¬ Accept P l (H.ann.sub σ) := fun w => x.block (Accept.fits (w.red t) x.path)
  have q := dropSite (P := P) (k := k) s fun u => h (mark s u.ready).fits
  by_cases b : weight P k A < weight P k X
  · exact .inl (internal r b)
  by_cases v : weight P l (H.ann.sub σ) < weight P l L
  · exact .inr (.inr (internal t v))
  have w : weight P (k+H.ctx.length) H.ann < weight P l (H.ann.sub σ) := by omega
  obtain ⟨_, _, j, occ, f, _⟩ := (rising g w).used g
  exact .inr (.inl ⟨w, z, _, _, j, occ, f⟩)

/-- Quantify over every realization of this link, even if different
    choices expose the next assigned domain by different reductions. -/
def Needs (P : Spec S) (v w : Node S) :=
  ∀ {X Y H σ}, Red v.ann X → Site H X Y → ¬ Fits P v.level X Y →
    Fixes (v.level+H.ctx.length) w.level σ → Red (H.ann.sub σ) w.ann →
    Internal P v.level v.ann X ∨ External P (v.level+H.ctx.length) w.level σ H.ann ∨
      Internal P w.level (H.ann.sub σ) w.ann

theorem frequent {c : Nat → Node S} (d : ∀ i, (c i).bad P) (j : Nat) :
    ∃ i, j ≤ i ∧ Needs P (c i) (c (i+1)) := by
  let f := fun i => weight P (c i).level (c i).ann
  have w : ∃ i, j ≤ i ∧ f i ≤ f (i+1) := by
    apply Classical.byContradiction
    intro y
    have e : ∀ i, f (j+i) + i ≤ f j := by
      intro i
      induction i with
      | zero => exact Nat.le_refl _
      | succ i ih =>
        have l : ¬ f (j+i) ≤ f (j+i+1) := fun t => y ⟨j+i, by omega, t⟩
        rw [← Nat.add_assoc j i 1]
        omega
    have x := e (f j + 1)
    omega
  obtain ⟨i, u, v⟩ := w
  exact ⟨_, u, fun r s h g t => cause r s h g t (d (i+1)) v⟩

theorem persistent {v : Node S} (d : v.bad P) :
    ∃ c : Nat → Node S, c 0 = v ∧ (∀ i, (c i).bad P ∧ Edge P (c i) (c (i+1))) ∧
      ∀ j, ∃ i, j ≤ i ∧ Needs P (c i) (c (i+1)) := by
  obtain ⟨c, e, g⟩ := follow d
  exact ⟨c, e, g, frequent (fun i => (g i).1)⟩

end FrontierResearch.RigidPrefix
