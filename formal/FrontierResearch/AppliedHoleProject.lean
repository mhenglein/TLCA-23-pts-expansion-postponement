import FrontierResearch.AppliedHole

namespace FrontierResearch.AppliedHole
open Tm Regular
open Uniqueness (view unique)
open ContextStep (sh)
open Loop (Term s)
open Delay (P)
open SupplyReturn (Raised)
variable {Γ : List Term} {A B X Y T f g b c a d m n t r p q u : Term} {i j k l : Nat}
  {F : Term → Prop}

variable {o : Term}

def Closed (F : Term → Prop) := ∀ {m n}, F m → Red m n → F n

theorem Closed.up (w : Closed F) : Closed (Raised F) := by
  rintro _ n ⟨m, h, rfl⟩ r
  have p := r.ren Nat.pred
  rw [Thin.lower] at p
  refine ⟨_, w h p, ?_⟩
  rw [sh, ren_ren]
  refine (Spines.renId n).symm.trans (Thin.through r ?_)
  unfold sh
  rw [ren_ren, ren_ren]
  rfl

theorem noTree (d : D P Γ (pi X Y) (pi A B)) : False := by
  cases view d with
  | prod _ _ _ c =>
    obtain ⟨_, k, t⟩ := c.join
    obtain ⟨_, _, rfl, _⟩ := t.pi_inv
    cases k.fromSort

theorem clash (a : D P Γ o s) (b : D P Γ o (pi A B)) : False := by
  obtain ⟨_, k, t⟩ := (unique Reflection.oneSort.1 a b).join
  obtain ⟨_, _, rfl, _⟩ := t.pi_inv
  cases k.fromSort

theorem noFun (d : D P Γ s (pi A B)) : False := by
  cases view d with
  | ax _ c =>
    obtain ⟨_, k, t⟩ := c.join
    obtain ⟨_, _, rfl, _⟩ := t.pi_inv
    cases k.fromSort

/-- The new term has an ordinary typing. In particular one cannot
    keep the application constructor and erase its operator to ★. -/
theorem Trim.project (w : Closed F) (x₀ : D P Γ o s) (r : Red m t) (h : Trim F o m n) (d : D P Γ n T) :
    ∃ u, Red n u ∧ Trim F o t u := by
  induction r generalizing F Γ n T o with
  | refl => exact ⟨_, .refl, h⟩
  | trans _ _ i j =>
    obtain ⟨_, l, p⟩ := i w x₀ h d
    obtain ⟨_, k, q⟩ := j w x₀ p (Subject.reduction d l)
    exact ⟨_, l.trans k, q⟩
  | beta =>
    cases h with
    | cut => exact ⟨_, .refl, .cut⟩
    | point => exact ⟨_, .refl, .point⟩
    | tree => exact ⟨_, .refl, .tree⟩
    | wrap u => exact ⟨_, constantRed o .beta, .wrap (w u .beta)⟩
    | app f a =>
      cases f with
      | cut => cases view d with | app g => exact (noFun g).elim
      | point => cases view d with | app g => exact (clash x₀ g).elim
      | tree => cases view d with | app g => exact (noTree g).elim
      | wrap _ =>
        refine ⟨_, Red.beta.trans ?_, (Trim.same _).inst .point⟩
        rw [sh, inst_ren_succ]
        exact .beta
      | lam _ b => exact ⟨_, .beta, b.inst a⟩
  | app r₁ r₂ i j =>
    cases h with
    | cut => exact ⟨_, .refl, .cut⟩
    | point => exact ⟨_, .refl, .point⟩
    | tree => exact ⟨_, .refl, .tree⟩
    | wrap u => exact ⟨_, constantRed o (.app r₁ r₂), .wrap (w u (.app r₁ r₂))⟩
    | app f a =>
      cases view d with
      | app g b =>
        obtain ⟨_, k, p⟩ := i w x₀ f g
        obtain ⟨_, l, q⟩ := j w x₀ a b
        exact ⟨_, .app k l, .app p q⟩
  | lam r₁ r₂ i j =>
    cases h with
    | cut => exact ⟨_, .refl, .cut⟩
    | point => exact ⟨_, .refl, .point⟩
    | tree => exact ⟨_, .refl, .tree⟩
    | wrap u => exact ⟨_, constantRed o (.lam r₁ r₂), .wrap (w u (.lam r₁ r₂))⟩
    | lam x b =>
      cases view d with
      | abs y g =>
        obtain ⟨_, z⟩ := domain g
        obtain ⟨_, k, p⟩ := i w x₀ x z
        obtain ⟨_, l, q⟩ := j (Closed.up w) (.wk x₀ z) b y
        exact ⟨_, .lam k l, .lam p q⟩
  | pi r₁ r₂ i j =>
    cases h with
    | cut => exact ⟨_, .refl, .cut⟩
    | point => exact ⟨_, .refl, .point⟩
    | tree => exact ⟨_, .refl, .tree⟩
    | wrap u => exact ⟨_, constantRed o (.pi r₁ r₂), .wrap (w u (.pi r₁ r₂))⟩
    | pi x b =>
      cases view d with
      | prod z y =>
        obtain ⟨_, k, p⟩ := i w x₀ x z
        obtain ⟨_, l, q⟩ := j (Closed.up w) (.wk x₀ z) b y
        exact ⟨_, .pi k l, .pi p q⟩

end FrontierResearch.AppliedHole
