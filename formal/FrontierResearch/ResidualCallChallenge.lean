import FrontierResearch.ResidualCallCross

namespace FrontierResearch.ResidualCall
open Tm Regular
open NormalTelescope (feed)
open Uniqueness (piParts)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {s t : S} {A B X Y T U V W F : Tm S}
  {u v a b c g h n r x y : Tm S} {σ : Nat → Tm S} {i j l : Nat}

/-- A well-founded challenge. At a sort or product each legal reply
    must itself be defeated. The height need not be a natural number. -/
inductive Block (P : Spec S) : List (Tm S) → Tm S → Tm S → Prop
  | move {Γ Δ T U σ : _} : MapTo P .ordinary Γ Δ σ →
      Block P Δ (T.sub σ) (U.sub σ) → Block P Γ T U
  | cut {Γ T U X : _} : Red T X → Block P Γ X U → Block P Γ T U
  | test {Γ T U s : _} : R P Γ T (sort s) →
      (∀ W, Red U W → R P Γ W (sort s) → Block P Γ T W) → Block P Γ T U
  | feed {Γ A B U a V : _} : D P Γ a V → Conv V A →
      (∀ X Y, Red U (pi X Y) → Block P Γ (B.inst a) (Y.inst a)) →
      Block P Γ (pi A B) U

structure Fits (P : Spec S) (Γ : List (Tm S)) (T U : Tm S) : Prop where
  conv : Conv T U
  win : ¬ Block P Γ T U

theorem Fits.move (h : Fits P Γ T U) (j : MapTo P .ordinary Γ Δ σ) :
    Fits P Δ (T.sub σ) (U.sub σ) :=
  ⟨convSub h.conv _, fun b => h.win (.move j b)⟩

theorem Fits.change (h : Fits P Γ T U) (j : MapTo P .ordinary Γ Δ var) :
    Fits P Δ T U := by
  simpa only [sub_id] using h.move j

theorem Fits.cut (h : Fits P Γ T U) (r : Red T X) : Fits P Γ X U :=
  ⟨(Conv.red r).symm.trans h.conv, fun b => h.win (.cut r b)⟩

theorem Fits.test (h : Fits P Γ T U) (x : R P Γ T (sort s)) :
    ∃ W, Red U W ∧ R P Γ W (sort s) ∧ Fits P Γ T W := by
  apply Classical.byContradiction
  intro n
  apply h.win
  refine .test x ?_
  intro W r y
  exact Classical.byContradiction fun u => n ⟨_, r, y, h.conv.trans (.red r), u⟩

theorem Fits.feed (h : Fits P Γ (pi A B) U) (x : D P Γ a V) (c : Conv V A) :
    ∃ X Y, Red U (pi X Y) ∧ Conv V X ∧ Fits P Γ (B.inst a) (Y.inst a) := by
  apply Classical.byContradiction
  intro n
  apply h.win
  refine .feed x c ?_
  intro X Y r
  obtain ⟨l, t⟩ := piParts (h.conv.trans (.red r))
  exact Classical.byContradiction fun u => n ⟨_, _, r, c.trans l, convSub t _, u⟩

abbrev Relation (S : Type u) := List (Tm S) → Tm S → Tm S → Prop

structure Closed (P : Spec S) (F : Relation S) : Prop where
  conv : ∀ {Γ T U}, F Γ T U → Conv T U
  move : ∀ {Γ Δ T U σ}, F Γ T U → MapTo P .ordinary Γ Δ σ → F Δ (T.sub σ) (U.sub σ)
  cut : ∀ {Γ T U X}, F Γ T U → Red T X → F Γ X U
  test : ∀ {Γ T U s}, F Γ T U → R P Γ T (sort s) → ∃ W, Red U W ∧ R P Γ W (sort s) ∧ F Γ T W
  feed : ∀ {Γ A B U a V}, F Γ (pi A B) U → D P Γ a V → Conv V A →
    ∃ X Y, Red U (pi X Y) ∧ F Γ (B.inst a) (Y.inst a)

theorem Closed.fits {F : Relation S} (v : Closed P F) (h : F Γ T U) : Fits P Γ T U := by
  refine ⟨v.conv h, ?_⟩
  intro b
  induction b with
  | move j _ i => exact i (v.move h j)
  | cut r _ i => exact i (v.cut h r)
  | test x _ i =>
    obtain ⟨_, r, y, g⟩ := v.test h x
    exact i _ r y g
  | feed x c _ i =>
    obtain ⟨_, _, r, g⟩ := v.feed h x c
    exact i _ _ r g

end FrontierResearch.ResidualCall
