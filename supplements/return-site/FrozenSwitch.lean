import FrozenArrow
import FrontierResearch.InteriorSupplyFinal

namespace FrontierResearch.Frozen
open Tm Regular
open NormalTelescope (applyConv)
open Uniqueness (piParts)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {G Γ Δ Z : List (Tm S)} {s t : S} {A B X Y T U V W F : Tm S}
  {u v a b c f g h n r x y z m : Tm S} {σ τ : Nat → Tm S} {i j l : Nat}
open FreshApplied (Fresh)
open ReturnSite (input lhs rhs argument first second actual place)
variable {e p : S} {L M : Tm S}

open ResidualCall (Site Source)

theorem Fits.trans (f : Fits P G Γ T U) (g : Fits P G Γ U V) : Fits P G Γ T V := by
  refine ⟨f.conv.trans g.conv, ?_⟩
  intro b
  induction b generalizing U with
  | move j _ i => exact i (f.move j) (g.move j)
  | cut d _ i => exact i (f.cut d) g
  | test x _ i =>
    obtain ⟨_, l, y, u⟩ := f.test x
    obtain ⟨_, t, z, w⟩ := (g.cut l).test y
    exact i _ t z u w
  | feed x c _ i =>
    obtain ⟨_, _, l, p, u⟩ := f.feed x c
    obtain ⟨_, _, t, _, w⟩ := (g.cut l).feed x p
    exact i _ _ t u w

theorem refute (x : R P (A :: G) b B) (h : ¬ HeadCall.CanType P G (b.inst a)) :
    ¬ Answer P G [] a A := by
  intro y
  obtain ⟨_, _, t⟩ := replace x y
  exact h ⟨_, t⟩

/-- The fixed input G is protected for the entire challenge. -/
def Switch (P : Spec S) (G : List (Tm S)) (A V a : Tm S) (H : Source S) :=
  ∃ X Y s, Red A X ∧ Site H X Y ∧ Red Y V ∧ D P G X (sort s) ∧ D P G a X ∧
    ¬ Answer P G [] a X ∧ Answer P G [] a Y ∧ Block P G [] X Y

theorem switch (h : R P G A (sort s)) (r : Red A V) (y : R P G a V)
    (k : ¬ Answer P G [] a A) : ∃ H, Switch P G A V a H := by
  have g : Answer P G [] a V := ⟨_, .same, y⟩
  obtain ⟨X, Y, H, l, t, j, n, b⟩ :=
    DomainDescent.cut (Q := fun U => ¬ Answer P G [] a U) r k (fun z => z g)
  have v := Classical.byContradiction b
  have z := t.event.one.red
  have f : Block P G [] X Y := by
    apply Classical.byContradiction
    intro p
    obtain ⟨_, d, u⟩ := v
    exact n ⟨_, (show Fits P G [] X Y from ⟨.red z, p⟩).trans d, u⟩
  have d := Subject.reduction (Subject.sound h) l
  have u := Has.conv rfl (Subject.sound y) d (.symm (.red (z.trans j)))
  exact ⟨_, _, _, _, l, t, j, d, u, n, v, f⟩

theorem lost (h : R P G A (sort s)) (x : R P (A :: G) b B) (r : Red A V)
    (y : R P G a V) (n : ¬ HeadCall.CanType P G (b.inst a)) :
    ¬ Answer P G [] a A ∧ Block P G [] A V ∧ ∃ H, Switch P G A V a H := by
  have k := refute x n
  exact ⟨k, Classical.byContradiction fun q => k ⟨_, ⟨.red r, q⟩, y⟩, switch h r y k⟩

theorem interior {E c : Tm S} {σ : Nat → Tm S}
    (h : InteriorSupply.Survives P G Δ σ E A L c) :
    ∃ V, Red L V ∧ R P G (σ Δ.length) V ∧ ¬ Answer P G [] (σ Δ.length) L ∧
      Block P G [] L V ∧ ∃ H, Switch P G L V (σ Δ.length) H := by
  obtain ⟨_, _, _, ⟨_, _, _, p, x, y, d, _, k, _⟩, _⟩ := h
  obtain ⟨_, l⟩ := domain p
  exact ⟨_, d, y, lost l x d y (fun t => k ⟨_, .refl, t⟩)⟩

theorem excludesReturn (w : Fresh P e) (H : Source S) :
    ¬ Switch P (input e) (lhs e) (rhs e) (argument e) H := by
  rintro ⟨_, _, _, d, _, _, _, _, n, _⟩
  obtain ⟨_, k, x⟩ := answered w
  exact n ⟨_, k.cut d, x⟩

end FrontierResearch.Frozen
