import FrontierResearch.ThreeInputsFinal

namespace FrontierResearch.RigidPrefix
open Tm Regular
open ContextStep (sh)
open NormalTelescope (feed)
open Uniqueness (piParts)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {s t : S} {A B X Y T U W : Tm S}
  {u a b g h n r x y : Tm S} {rest : List (Tm S)} {σ τ : Nat → Tm S} {i j k l : Nat}

/-- The k youngest indices can have arbitrary images. The rest
    remain in order and unchanged, below l new binders. -/
def Fixes (k l : Nat) (σ : Nat → Tm S) := ∀ i, σ (k+i) = var (l+i)

theorem Fixes.id : Fixes k k (var : Nat → Tm S) := fun _ => rfl

theorem Fixes.up (g : Fixes k l σ) : Fixes (k+1) (l+1) (lift σ) := by
  intro i
  rw [Nat.succ_add, Nat.succ_add, lift, g]
  rfl

theorem Fixes.wk : Fixes k (k+1) (fun i => (var (i+1) : Tm S)) := by
  intro i
  rw [Nat.succ_add]

theorem Fixes.plug (a : Tm S) : Fixes (k+1) k (single a) := by
  intro i
  rw [Nat.succ_add]
  rfl

theorem Fixes.comp (g : Fixes k l σ) (y : Fixes l j τ) :
    Fixes k j (fun i => (σ i).sub τ) := by
  intro i
  change (σ (k+i)).sub τ = _
  rw [g]
  exact y i

theorem Fixes.rigid (g : Fixes 0 l σ) : σ = fun i => var (l+i) := by
  funext i
  simpa using g i

/-- Test in all contexts and allow arbitrary actuals, even raw ones.
    Only a move on the flexible indices can change the ambient supply. -/
inductive Block (P : Spec S) : Nat → Tm S → Tm S → Prop
  | move {k l T U σ : _} : Fixes k l σ →
      Block P l (T.sub σ) (U.sub σ) → Block P k T U
  | cut {k T U X : _} : Red T X → Block P k X U → Block P k T U
  | test {Γ k T U s : _} : R P Γ T (sort s) →
      (∀ W, Red U W → R P Γ W (sort s) → Block P k T W) → Block P k T U
  | feed {k A B U : _} (a : Tm S) :
      (∀ X Y, Red U (pi X Y) → Block P k (B.inst a) (Y.inst a)) →
      Block P k (pi A B) U

structure Fits (P : Spec S) (k : Nat) (T U : Tm S) : Prop where
  conv : Conv T U
  win : ¬ Block P k T U

theorem Fits.move (h : Fits P k T U) (j : Fixes k l σ) :
    Fits P l (T.sub σ) (U.sub σ) :=
  ⟨convSub h.conv _, fun b => h.win (.move j b)⟩

theorem Fits.wk (h : Fits P k T U) : Fits P (k+1) (sh T) (sh U) := by
  simp only [sh, ren_as_sub]
  exact h.move .wk

theorem Fits.cut (h : Fits P k T U) (r : Red T X) : Fits P k X U :=
  ⟨(Conv.red r).symm.trans h.conv, fun b => h.win (.cut r b)⟩

theorem Fits.test (h : Fits P k T U) (x : R P Γ T (sort s)) :
    ∃ W, Red U W ∧ R P Γ W (sort s) ∧ Fits P k T W := by
  apply Classical.byContradiction
  intro n
  apply h.win
  refine .test x ?_
  intro W r y
  exact Classical.byContradiction fun u => n ⟨_, r, y, h.conv.trans (.red r), u⟩

theorem Fits.feed (h : Fits P k (pi A B) U) (a : Tm S) :
    ∃ X Y, Red U (pi X Y) ∧ Conv A X ∧ Fits P k (B.inst a) (Y.inst a) := by
  apply Classical.byContradiction
  intro n
  apply h.win
  refine .feed a ?_
  intro X Y r
  obtain ⟨l, t⟩ := piParts (h.conv.trans (.red r))
  exact Classical.byContradiction fun u => n ⟨_, _, r, l, convSub t _, u⟩

end FrontierResearch.RigidPrefix
