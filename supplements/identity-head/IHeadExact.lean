import IHeadOriginal

namespace FrontierResearch.IdentityHead
open Tm Regular Root Uniqueness
open Spines (Spine feed renId changeH)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
open ClosedWorld (K World Lower Upper)
open TwinStream (Head)
open WeakHead (Step)
universe u
variable {S : Type u} {P : Spec S} {e s : S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {σ : Nat → Tm S} {j : Nat}
  {X Y A B T U f d k i m n b a : Tm S} {xs : List (Tm S)}

open ContextStep (sh)

/-- An application to the fresh variable exposes a lambda in the
    original term if the resulting root is no longer an application. -/
theorem invert (q : Red (app (sh m) (var 0)) n)
    (stop : ∀ f a, n ≠ app f a) : ∃ A, Red m (lam A n) := by
  obtain ⟨_, _, p, y, z⟩ := fromApp q
  cases NF.var.frozen y
  rcases z with eq | ⟨_, _, rfl, d⟩
  · exact (stop _ _ eq).elim
  obtain ⟨g, u, eq⟩ := UpperCall.pull p
  cases g with
  | lam A b =>
    change lam _ _ = lam _ _ at eq
    cases eq
    rw [ContextStep.cancel] at d
    exact ⟨_, u.trans (.lam .refl d)⟩
  | _ => cases eq

theorem literal (d : D P Γ i (H e)) (q : Red (generic i) (var 0)) : Red i (identity e) := by
  obtain ⟨B, p⟩ := invert (m := app (sh i) (var 0)) q (fun _ _ h => by cases h)
  obtain ⟨A, y⟩ := invert p (fun _ _ h => by cases h)
  have z := Subject.reduction d y
  cases view z with
  | abs v _ c =>
    obtain ⟨k, l⟩ := piParts (X := sort e) (Y := pi (var 0) (var 1)) c
    obtain ⟨_, r, t⟩ := k.join
    cases t.fromSort
    cases view v with
    | abs _ _ u =>
      obtain ⟨_, w, h⟩ := (piParts (u.trans l)).1.join
      cases NF.var.frozen h
      exact y.trans (.lam r (.lam w .refl))

theorem ofIdentity (h : Red i (identity e)) (X a : Tm S) : Red (app (app i X) a) a :=
  .trans (.app (.app h .refl) .refl) (.trans (.app .beta .refl) .beta)

theorem identityIff (r : Rules P e) (d : D P Γ i (H e)) :
    Red i (identity e) ↔ Returns i := by
  constructor
  · intro h
    exact ofProduct (A := sort e) (B := sort e) r d (ofIdentity h (sort e) (pi (sort e) (sort e)))
  · exact fun h => literal d h.red

theorem productive (r : Rules P e) (d : D P Γ i (H e)) :
    (∃ X a A B, Red (app (app i X) a) (pi A B)) ↔ Red i (identity e) := by
  rw [identityIff r d]
  exact ⟨by rintro ⟨_, _, _, _, q⟩; exact ofProduct r d q,
    fun h => ⟨sort e, H e, _, _, (h.apply _ _).red⟩⟩

end FrontierResearch.IdentityHead
