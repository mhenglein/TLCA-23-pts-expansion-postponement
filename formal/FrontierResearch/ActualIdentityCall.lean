import FrontierResearch.ActualIdentityBody

namespace FrontierResearch.ActualIdentity
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules Tel Supply prod closeProd)
open NormalReturn (arr)
open ClosedReturn (Lost)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e : S} {m A C E : Tm S}
  {σ : Nat → Tm S} {q : Tm S}

def call (e : S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) :=
  app (lam (old Z E) (body e Z Γ σ E (hvar Γ))) (ident (prod Z E))

theorem typed (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e))
    (d : Supply P Z Γ σ) : R P [] (call e Z Γ σ E) (sort e) := by
  have y := closeProd r z x
  have b := SingleChange.arrow r y (closeProd r z (copySorted r z x))
  have m := original r z x d
  have h := (valid m).sorts r.ax
  have l := Has.abs m (Has.prod b h (r.rule _))
  exact .app (B := sort e) (.reduce rfl l (.pi (oldRed r z x) .refl)) (identity r y)

theorem change (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e))
    (d : Supply P Z Γ σ) (no : Lost P Γ (E.sub σ)) :
    SingleChange.Change P [] (old Z E) (arr (prod Z E) (prod Z E))
      (body e Z Γ σ E (hvar Γ)) := by
  have y := closeProd r z x
  have a := SingleChange.arrow r y y
  refine ⟨⟨_, before r z x d⟩, ⟨_, a⟩, .red (oldRed r z x), ?_⟩
  intro V k t b
  have j := reopen r z x d (Tel.nil.valid.extend a) ⟨_, _, k, b⟩
  obtain ⟨_, _, l, u⟩ := recoverVariable r z x d j
  exact no l _ u

theorem actual (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (n : NF E)
    (d : Supply P Z Γ σ) (no : Lost P Γ (E.sub σ)) :
    Lost P [] ((body e Z Γ σ E (hvar Γ)).inst (ident (prod Z E))) := by
  rw [plug r z x d (identity r (closeProd r z x))]
  intro V k t b
  have j := reopen r z x d Tel.nil.valid ⟨_, _, k, b⟩
  obtain ⟨_, _, l, u⟩ := recoverSupply r z x n d j
  exact no l _ u

theorem rootFailure (d : R P [] (app (lam A C) q) (sort e))
    (b : Lost P [] (C.inst q)) : ¬ EP P := by
  intro ep
  have x := Subject.reduction (Subject.sound d) Red.beta
  exact b .refl _ (Repair.exactSort (Repair.drop (ep _ _ _ x)))

end FrontierResearch.ActualIdentity
