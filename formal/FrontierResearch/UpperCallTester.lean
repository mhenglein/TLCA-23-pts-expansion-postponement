import FrontierResearch.UpperCallBody

namespace FrontierResearch.UpperCall
open Tm Regular
open NormalTelescope (Rules)
open Spines (Test Safe Spine feed expandH changeH)
open FirstGap (Upper Lower)
open Root (Handles)
open Alternating (openLow)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q s t : S} {A X T U V W : Tm S}
  {a b c d f g h n r w x y z : Tm S} {args rest : List (Tm S)} {ρ : Nat → Nat} {i j k l : Nat}

theorem piSort (r : Rules P e) (x : R P Γ X (sort s)) : R P Γ (pi X (sort e)) (sort e) :=
  .prod x ((valid x).extend x |>.sorts r.ax) (r.rule _)

theorem emptyTester (r : Rules P e) (k : R P Γ (var i) (pi W (sort e)))
    (p : Spine P (Upper P) Γ T args U) (c : Conv U W)
    (h : Handles P Γ T (sort s)) :
    Handles P Γ (tester i T args) (pi T (sort e)) := by
  intro n d
  obtain ⟨_, _, rfl, j, b⟩ := Root.fromLam (A := T) (b := body i args) d
  obtain ⟨_, _, l, q, x⟩ := h j
  rw [q.fromSort] at x
  obtain ⟨_, _, u, z, y⟩ := bodyHandles k p c x (j.trans l) b
  rw [z.fromSort] at y
  exact ⟨_, _, .lam l u, .pi (j.trans l) .refl, .abs y (piSort r x)⟩

theorem testerPass (r : Rules P e) (k : R P Γ (var i) (pi W (sort e)))
    (p : Spine P (Upper P) Γ T args U) (c : Conv U W)
    (h : Handles P Γ T (sort s)) :
    Test P (Lower P) Γ (tester i T args) (pi T (sort e)) := by
  intro rest V path
  cases path with
  | nil z => exact changeH (emptyTester r k p c h) z
  | @cons _ a _ _ _ _ _ z _ _ l tail =>
    obtain ⟨x, y⟩ := components z
    have g := ((openLow P l).2.2.here (valid k)).change x.symm
    have hit : Handles P Γ (app (var i) (feed a args)) (sort e) := fun h => applied k p c g h
    rw [← bodyInst] at hit
    intro n d
    exact (sortTest (expandH hit (Red.beta (A := T)))) (tail.change (convSub y (single _))) d

theorem testerUpper (r : Rules P e) (k : R P Γ (var i) (pi W (sort e)))
    (p : Spine P (Upper P) Γ T args U) (c : Conv U W) (w : R P Γ W (sort t))
    (x : R P Γ T (sort s)) (h : Safe P (Lower P) Γ T (sort s)) :
    Upper P Γ (tester i T args) (pi T (sort e)) := by
  have dp := Subject.sound (piSort r x)
  refine ⟨?_, ⟨_, dp⟩, ?_⟩
  · have b := weaken x
    have f := applyList (moveList b p) (.start (Subject.sound x))
      (Subject.sound (b.only w)) (Spines.convRen c _)
    exact .abs (.app (Subject.sound (b.only k)) f) dp
  intro Δ ρ a
  change Test _ _ _ ((tester _ _ _).ren _) ((pi _ _).ren _)
  rw [testerRen]
  exact testerPass r (a.only k) (moveList a p) (Spines.convRen c _) (h a).empty

end FrontierResearch.UpperCall
