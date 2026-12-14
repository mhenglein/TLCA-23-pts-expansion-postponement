import FrontierResearch.FreshAppliedTrim

namespace FrontierResearch.FreshApplied
open Tm Regular
open Uniqueness (view)
open ContextStep (sh)
open SupplyReturn (Raised)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p q r s t : S}
  {A B X Y T U V W f g b c a d m n z w : Tm S} {i j k l : Nat} {F : Tm S → Prop}

def Closed (F : Tm S → Prop) := ∀ {m n}, F m → Red m n → F n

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

theorem noFun (d : D P Γ (sort s) (pi A B)) : False := by
  cases view d with
  | ax _ c =>
    obtain ⟨_, k, t⟩ := c.join
    obtain ⟨_, _, rfl, _⟩ := t.pi_inv
    cases k.fromSort

/-- The new term has an ordinary typing. In particular one cannot
    keep the application constructor and erase its operator to e. -/
theorem Trim.project (w : Closed F) (r : Red m z) (h : Trim e F m n) (d : D P Γ n T) :
    ∃ u, Red n u ∧ Trim e F z u := by
  induction r generalizing F Γ n T with
  | refl => exact ⟨_, .refl, h⟩
  | trans _ _ i j =>
    obtain ⟨_, l, p⟩ := i w h d
    obtain ⟨_, k, q⟩ := j w p (Subject.reduction d l)
    exact ⟨_, l.trans k, q⟩
  | beta =>
    cases h with
    | cut => exact ⟨_, .refl, .cut⟩
    | tree => exact ⟨_, .refl, .tree⟩
    | wrap u => exact ⟨_, constantRed .beta, .wrap (w u .beta)⟩
    | app f a =>
      cases f with
      | cut => cases view d with | app g => exact (noFun g).elim
      | tree => cases view d with | app g => exact (noTree g).elim
      | wrap _ =>
        refine ⟨_, Red.beta.trans ?_, (Trim.same _).inst .cut⟩
        rw [sh, inst_ren_succ]
        exact .beta
      | lam _ b => exact ⟨_, .beta, b.inst a⟩
  | app r₁ r₂ i j =>
    cases h with
    | cut => exact ⟨_, .refl, .cut⟩
    | tree => exact ⟨_, .refl, .tree⟩
    | wrap u => exact ⟨_, constantRed (.app r₁ r₂), .wrap (w u (.app r₁ r₂))⟩
    | app f a =>
      cases view d with
      | app g b =>
        obtain ⟨_, k, p⟩ := i w f g
        obtain ⟨_, l, q⟩ := j w a b
        exact ⟨_, .app k l, .app p q⟩
  | lam r₁ r₂ i j =>
    cases h with
    | cut => exact ⟨_, .refl, .cut⟩
    | tree => exact ⟨_, .refl, .tree⟩
    | wrap u => exact ⟨_, constantRed (.lam r₁ r₂), .wrap (w u (.lam r₁ r₂))⟩
    | lam x b =>
      cases view d with
      | abs y g =>
        obtain ⟨_, z⟩ := domain g
        obtain ⟨_, k, p⟩ := i w x z
        obtain ⟨_, l, q⟩ := j (Closed.up w) b y
        exact ⟨_, .lam k l, .lam p q⟩
  | pi r₁ r₂ i j =>
    cases h with
    | cut => exact ⟨_, .refl, .cut⟩
    | tree => exact ⟨_, .refl, .tree⟩
    | wrap u => exact ⟨_, constantRed (.pi r₁ r₂), .wrap (w u (.pi r₁ r₂))⟩
    | pi x b =>
      cases view d with
      | prod z y =>
        obtain ⟨_, k, p⟩ := i w x z
        obtain ⟨_, l, q⟩ := j (Closed.up w) b y
        exact ⟨_, .pi k l, .pi p q⟩

theorem Trim.assigned (w : Closed F) (r : Red T V) (h : Trim e F T U) (y : D P Γ m U) :
    ∃ W, Red U W ∧ Trim e F V W := by
  rcases regular y with ⟨_, rfl⟩ | ⟨_, d⟩
  · cases h with
    | cut => exact ⟨_, .refl, .cut⟩
    | sort => cases r.fromSort; exact ⟨_, .refl, .sort⟩
  exact h.project w r d

end FrontierResearch.FreshApplied
