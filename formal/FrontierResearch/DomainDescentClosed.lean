import FrontierResearch.DomainDescentSafe

namespace FrontierResearch.DomainDescent
open Tm Regular
open NormalTelescope (prod closed)
open BareResult (Bare)
open FreshApplied (Fresh)
open DependentRead (Allows)
open ResidualCall (Source Site Failure)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e s t : S} {A L V : Tm S}
  {u a c f g h m n r w x y z : Tm S} {σ : Nat → Tm S} {i j k : Nat} {H H₁ : Source S}

def Shut (A : Tm S) := ∀ σ, A.sub σ = A

/-- A closed domain can contain arbitrary applications and lambdas.
    Its internal annotations must already satisfy the test. -/
theorem shut (g : Good P L) (c : Shut L) : Safe P L := by
  intro σ A Γ s V a t x r y
  rw [c] at t
  exact ⟨_, fits (g.red (stable P) t) (Subject.sound x) (.red r), y⟩

theorem build (z : Cover (fun A => Shut A ∨ Safe P A) m) : Good P m := by
  induction z with
  | sort => exact .sort
  | var => exact .var
  | app _ _ i j => exact .app i j
  | pi _ _ i j => exact .pi i j
  | lam h _ _ i j => exact .lam (by rcases h with c | k; exact shut i c; exact k) i j

theorem closedAnnotations (P : Spec S) (z : Cover Shut m) : Good P m := by
  induction z with
  | sort => exact .sort
  | var => exact .var
  | app _ _ i j => exact .app i j
  | pi _ _ i j => exact .pi i j
  | lam h _ _ i j => exact .lam (shut i h) i j

theorem noEdge (k : Safe P H.ann) (h : Edge P H H₁) : False := by
  obtain ⟨_, _, _, _, _, _, ⟨_, _, u, _⟩, ⟨_, x⟩, y, r, n, _⟩ := h
  exact n (k u x r y)

theorem descend (g : Good P m) (h : Site H m n) : ¬ Failure P (H.over Γ) :=
  fun f => ResidualCall.failure.mpr f (safeReturn (H := H.over Γ) (g.site h))

theorem bare (h : Bare m) : Good P m := by
  induction h with
  | sort => exact .sort
  | var => exact .var
  | app _ _ i j => exact .app i j
  | prod _ _ i j => exact .pi i j

theorem fromRigid (w : Fresh P e) (h : Cover (fun A => Shut A ∨ Allows P e A) m) :
    Good P m := by
  induction h with
  | sort => exact .sort
  | var => exact .var
  | app _ _ i j => exact .app i j
  | pi _ _ i j => exact .pi i j
  | lam u _ _ i j => exact .lam (by rcases u with c | k; exact shut i c; exact allows w k) i j

end FrontierResearch.DomainDescent
