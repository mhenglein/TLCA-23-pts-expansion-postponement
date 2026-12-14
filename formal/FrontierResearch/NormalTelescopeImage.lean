import FrontierResearch.NormalTelescopeCast
import FrontierResearch.NormalTelescopeEnriched

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}
open NormalReturn (arr arrRen)
variable {w v u : Params P} {ψ : Nat → Nat}
variable {M N F G : Tm S} {o : S}

/-- A represented sorting keeps the literal sort even if it has no axiom. -/
structure Model (w : Params P) (Δ : List (Tm S)) (A : Tm S) (s : S) (X : Tm S) : Prop where
  typed : R P (Δ ++ w.ctx) X (sort s)
  nf : NF X
  red : Red (X.sub (lifted Δ w.sub)) A

theorem Model.shift (x : Model w Δ A s X) (d : Locals w Γ Δ) (h : Later w v ρ) :
    Model v (move Δ ρ) A s (X.ren (raised Δ ρ)) := by
  refine ⟨d.shift h x.typed, x.nf.ren _, ?_⟩
  rw [h.spec]; exact x.red

theorem Locals.more (d : Locals w Γ Δ) (x : Model w Δ A s X) :
    Locals w (A :: Γ) (X :: Δ) := .cons d x.nf x.typed x.red

theorem Model.product (x : Model w Δ A s X) (y : Model w (X :: Δ) B t Y)
    (g : P.rule s t o) : Model w Δ (pi A B) o (pi X Y) :=
  ⟨.prod x.typed y.typed g, .pi x.nf y.nf, .pi x.red y.red⟩

/-- A general judgment. Only literal sorts may lack a sorting. -/
structure Image (w : Params P) (Δ : List (Tm S)) (m T M X : Tm S) : Prop where
  typed : R P (Δ ++ w.ctx) M X
  nm : NF M
  nx : NF X
  subj : Red (M.sub (lifted Δ w.sub)) m
  ty : Red (X.sub (lifted Δ w.sub)) T
  fixed : ∀ s, T = sort s → X = sort s
  status : (∃ s, R P (Δ ++ w.ctx) X (sort s)) ∨ ∃ s, X = sort s

theorem Model.image (x : Model w Δ A s X) : Image w Δ A (sort s) X (sort s) :=
  ⟨x.typed, x.nf, .sort, x.red, .refl, fun _ e => e, .inr ⟨_, rfl⟩⟩

def Result (w : Params P) (Δ : List (Tm S)) (m T : Tm S) :=
  ∃ v ρ M X, Later w v ρ ∧ Image v (move Δ ρ) m T M X

theorem Image.done (x : Image w Δ m T M X) : Result w Δ m T :=
  ⟨_, _, _, _, Later.same w, by rw [moveId]; exact x⟩

theorem Result.before (h : Later w v ρ) (x : Result v (move Δ ρ) m T) : Result w Δ m T := by
  obtain ⟨_, _, _, _, j, k⟩ := x
  exact ⟨_, _, _, _, h.thenDo j, by rw [moveComp] at k; exact k⟩

def Represents (P : Spec S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∀ {w : Params P} {Δ}, Locals w Γ Δ → Result w Δ m T

theorem Represents.atSort (i : Represents P Γ A (sort s)) (d : Locals w Γ Δ) :
    ∃ v ρ X, Later w v ρ ∧ Model v (move Δ ρ) A s X := by
  obtain ⟨_, _, _, _, h, x⟩ := i d
  have t := x.typed
  rw [x.fixed s rfl] at t
  exact ⟨_, _, _, h, t, x.nm, x.subj⟩

theorem hasAxiom (j : D P Γ (sort s) (sort t)) : ∃ p, P.ax s p := by
  cases Uniqueness.view j with
  | ax g _ => exact ⟨_, g⟩

theorem Image.sortable (x : Image w Δ m T M X) (y : D P Γ U (sort s))
    (c : Conv T U) : ∃ t, R P (Δ ++ w.ctx) X (sort t) := by
  rcases x.status with h | ⟨p, rfl⟩
  · exact h
  have pr : Red (sort p) T := x.ty
  obtain ⟨_, l, r⟩ := ((Conv.red pr).trans c).join
  rw [l.fromSort] at r
  obtain ⟨_, g⟩ := hasAxiom (Subject.reduction y r)
  exact ⟨_, (valid x.typed).sorts g⟩

end FrontierResearch.NormalTelescope
