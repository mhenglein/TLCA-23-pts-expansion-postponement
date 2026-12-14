import FrontierResearch.ThreeInputsJump

namespace FrontierResearch.ThreeInputs
open Tm Regular
open NormalTelescope (Rules seven sevenNF)
open HeadCall (CanType)
open ExtraArgument.Fixed (NF)
open Penultimate (Seed applied)
open TwinStream (Head)
open PredicateBinder (base testTy)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e t : S} {A B L V I F : Tm S}
  {u a b f g h m r x y : Tm S} {σ : Nat → Tm S} {k l lo : Nat}

theorem Call.atLambda (u : Call P e Γ f A B a) (l : lo < Γ.length) :
    LambdaInput.AtLambda P lo := by
  obtain ⟨L, b, rfl⟩ := u.argument
  refine ⟨_, _, _, _, _, _, _, _, l, u.term, u.fn, u.arg, u.form, ?_, u.head.red,
    (sevenNF e).ren _, fun _ x => u.loss ⟨_, .refl, _, x⟩⟩
  intro V h
  cases u.type.frozen h
  exact ⟨_, _, .refl, u.form⟩

def Failure (P : Spec S) (e : S) (lo : Nat) :=
  ∃ Z Γ σ, lo < Γ.length ∧ Seed P e Z Γ σ ∧
    let m := input e Z σ
    Data P e Γ m ∧ Direct P e Γ m ∧ Via P e Γ m ∧
      Jump P e Γ (applied Z σ (seven e)) (applied Z σ (controlled e (seven e)))

theorem force (r : Rules P e) (t : ¬ NormalTelescope.Seven P e lo) : Failure P e lo := by
  obtain ⟨_, _, _, l, h⟩ := Penultimate.seed t
  have k := data r h
  exact ⟨_, _, _, l, h, k, k.directCall r, k.viaCall r, makeJump r h⟩

theorem Failure.notEP (h : Failure P e lo) : ¬ EP P := by
  obtain ⟨_, _, _, _, _, _, _, k, _⟩ := h
  exact Call.notEP k

theorem universal (lo : Nat) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Failure NormalTelescope.system none lo :=
  ⟨fun h => force NormalTelescope.rules (fun t => h ((NormalTelescope.universalSeven lo).mpr t)),
    fun u h => u.notEP (NormalTelescope.systemEP h)⟩

theorem star (lo : Nat) : ¬ EP Delay.P ↔ Failure Delay.P () lo :=
  ⟨fun h => force NormalTelescope.starRules (fun t => h ((NormalTelescope.singleSeven lo).mpr t)),
    Failure.notEP⟩

/-- The hypothesis tests a fixed operator on an open normal lambda.
    The hypothesis on the endpoint is only weak-head reachability. -/
def Test (P : Spec S) (e : S) (lo : Nat) (F : Tm S → Tm S) :=
  ∀ {Γ b}, lo < Γ.length → NF (lam (base e) b) → R P Γ (lam (base e) b) (testTy e) →
    Head (F (lam (base e) b)) (seven e) → CanType P Γ (seven e)

def runDirect (e : S) (m : Tm S) := app m (PredicateBinder.after e)

theorem needed {F₀ : Tm S → Tm S} (h : EP P) (g : ∀ {Γ m}, R P Γ m (testTy e) → R P Γ (F₀ m) (sort e)) :
    Test P e lo F₀ := by
  intro Γ b _ _ y t
  exact ⟨_, Repair.exactSort (Repair.drop (h _ _ _ (Subject.reduction (Subject.sound (g y)) t.red)))⟩

end FrontierResearch.ThreeInputs
