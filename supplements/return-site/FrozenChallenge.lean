import FrontierResearch.DomainDescentEdge

/-! C112 with a fixed ambient context G. A position Γ denotes Γ ++ G.
The challenger can change the newer binders. It can only weaken G.
At a product, request an argument with an actual R assignment. -/
namespace FrontierResearch.Frozen
open Tm Regular
open NormalTelescope (applyConv)
open Uniqueness (piParts)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {G Γ Δ Z : List (Tm S)} {s t : S} {A B X Y T U V W F : Tm S}
  {u v a b c f g h n r x y z m : Tm S} {σ τ : Nat → Tm S} {i j l : Nat}

structure Shift (P : Spec S) (G Γ Δ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  ordinary : MapTo P .ordinary (Γ ++ G) (Δ ++ G) σ
  fixed : ∀ i, σ (i + Γ.length) = var (i + Δ.length)

theorem Shift.up (j : Shift P G Γ Δ σ) (a : D P (Δ ++ G) (A.sub σ) (sort s)) :
    Shift P G (A :: Γ) (A.sub σ :: Δ) (lift σ) := by
  refine ⟨extend j.ordinary a, ?_⟩
  intro i
  simp only [List.length_cons, Nat.add_succ, lift, j.fixed, ren]

/-- A well-founded challenge. At a sort or product each legal reply
    must itself be defeated. The height need not be a natural number. -/
inductive Block (P : Spec S) (G : List (Tm S)) : List (Tm S) → Tm S → Tm S → Prop
  | move {Γ Δ T U σ : _} : Shift P G Γ Δ σ →
      Block P G Δ (T.sub σ) (U.sub σ) → Block P G Γ T U
  | cut {Γ T U X : _} : Red T X → Block P G Γ X U → Block P G Γ T U
  | test {Γ T U s : _} : R P (Γ ++ G) T (sort s) →
      (∀ W, Red U W → R P (Γ ++ G) W (sort s) → Block P G Γ T W) → Block P G Γ T U
  | feed {Γ A B U a V : _} : R P (Γ ++ G) a V → Conv V A →
      (∀ X Y, Red U (pi X Y) → Block P G Γ (B.inst a) (Y.inst a)) →
      Block P G Γ (pi A B) U

structure Fits (P : Spec S) (G : List (Tm S)) (Γ : List (Tm S)) (T U : Tm S) : Prop where
  conv : Conv T U
  win : ¬ Block P G Γ T U

theorem Fits.move (h : Fits P G Γ T U) (j : Shift P G Γ Δ σ) :
    Fits P G Δ (T.sub σ) (U.sub σ) :=
  ⟨convSub h.conv _, fun b => h.win (.move j b)⟩

theorem Fits.cut (h : Fits P G Γ T U) (r : Red T X) : Fits P G Γ X U :=
  ⟨(Conv.red r).symm.trans h.conv, fun b => h.win (.cut r b)⟩

theorem Fits.test (h : Fits P G Γ T U) (x : R P (Γ ++ G) T (sort s)) :
    ∃ W, Red U W ∧ R P (Γ ++ G) W (sort s) ∧ Fits P G Γ T W := by
  apply Classical.byContradiction
  intro n
  apply h.win
  refine .test x ?_
  intro W r y
  exact Classical.byContradiction fun u => n ⟨_, r, y, h.conv.trans (.red r), u⟩

theorem Fits.feed (h : Fits P G Γ (pi A B) U) (x : R P (Γ ++ G) a V) (c : Conv V A) :
    ∃ X Y, Red U (pi X Y) ∧ Conv V X ∧ Fits P G Γ (B.inst a) (Y.inst a) := by
  apply Classical.byContradiction
  intro n
  apply h.win
  refine .feed x c ?_
  intro X Y r
  obtain ⟨l, t⟩ := piParts (h.conv.trans (.red r))
  exact Classical.byContradiction fun u => n ⟨_, _, r, c.trans l, convSub t _, u⟩

theorem Fits.same : Fits P G Γ T T := by
  refine ⟨.red .refl, ?_⟩
  suffices ∀ {Δ T U}, Block P G Δ T U → Red U T → False from fun b => this b .refl
  intro Δ T U b
  induction b with
  | move _ _ i => exact fun r => i (r.sub _)
  | cut d _ i => exact fun r => i (r.trans d)
  | test x _ i => exact fun r => i _ r x .refl
  | feed _ _ _ i => exact fun r => i _ _ r .refl

theorem Fits.wk (h : Fits P G Γ T U) (x : R P (Γ ++ G) A (sort s)) :
    Fits P G (A :: Γ) (sh T) (sh U) := by
  simp only [sh, ren_as_sub]
  apply h.move
  have a := Subject.sound x
  refine ⟨⟨(valid a).extend a, ?_⟩, fun _ => rfl⟩
  intro i X l
  rw [← ren_as_sub]
  exact .wk ((valid a).vars l) a

end FrontierResearch.Frozen
