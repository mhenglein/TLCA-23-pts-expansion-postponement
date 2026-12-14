import FrontierResearch.FixedPredicateRecover

namespace FrontierResearch.FixedPredicate
open Tm Regular
open NormalTelescope (Rules Tel anywhere)
open SingleChange (SomeSort tag)
open HeadCall (CanType Recover)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e t : S} {A C Y T g d m : Tm S}

theorem atVariable (r : Rules P e) (v : Frame P e A Y C) (h : SomeSort P [Y] C) :
    CanType P [new e] (subject e A Y C (var 2)) := by
  have d := atNew r
  have g := Tel.nil.valid.extend d
  exact restore r v h g ((v.validAt (g.extend (anywhere (v.section r) g))).vars (thirdVar d _ _))

theorem atActual (r : Rules P e) (v : Frame P e A Y C) (h : SomeSort P [Y] C) :
    CanType P [] (subject e A Y C (actual e)) := by
  have g := Tel.nil.valid.extend (v.section r)
  exact restore r v h Tel.nil.valid (anywhere (typed r) (v.validAt g))

theorem present (t : CanType P Γ m) : Recover P Γ m := ⟨_, .refl, t⟩

def Exact (P : Spec S) (Γ : List (Tm S)) (m : Tm S) (R : Prop) :=
  (CanType P Γ m ↔ R) ∧ (Recover P Γ m ↔ R)

theorem exactIf (left : Recover P Γ m → Q) (right : Q → CanType P Γ m) :
    Exact P Γ m Q :=
  ⟨⟨left ∘ present, right⟩, ⟨left, present ∘ right⟩⟩

theorem pointwise (r : Rules P e) (v : Frame P e A Y C) :
    Exact P [simple e] (shortForm e A Y C) (SomeSort P [Y] C) ∧
    Exact P [new e] (subject e A Y C (var 2)) (SomeSort P [Y] C) ∧
    Exact P [] ((subject e A Y C (var 2)).inst (actual e)) (SomeSort P [Y] C) := by
  rw [plugFixed r v]
  exact ⟨exactIf (afterShort r v) (restoreSimple r v), exactIf (afterNew r v) (atVariable r v),
    exactIf (afterActual r v) (atActual r v)⟩

theorem tagged (r : Rules P e) (v : Valid P .only Γ) (h : SomeSort P Γ (tag e T m)) :
    Recover P Γ m := by
  obtain ⟨_, _, _, x, y, _⟩ := ContextForce.sortedBody r.ax (ActualIdentity.exposeTag v h)
  exact ⟨_, x, _, y⟩

end FrontierResearch.FixedPredicate
