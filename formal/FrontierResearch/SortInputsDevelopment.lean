import FrontierResearch.SortInputsSpine

namespace FrontierResearch.SortInputs
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open NormalTelescope (prod)
open NormalReturn (tr marked call plug markedRed fire devApp devInst smartDev)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q t : S}
  {A B L T f g b a d m n z w : Tm S} {σ : Nat → Tm S} {i j : Nat} {k l : Nat → Bool}

open Uniqueness (view)

theorem Ordinary.commutes (v : Ordinary P Γ Δ k σ) (x : D P Γ f (pi A B))
    (y : D P Γ a A) (h : marked k f = true) (e : tr k σ f = lam L b) :
    dev (b.inst (tr k σ a)) = (dev b).inst (dev (tr k σ a)) := by
  rcases split v x y h e with u | n
  · exact devInst u _
  exact Functions.commutesAt b (fun _ _ => n)

theorem chainDevelop (v : Ordinary P Γ Δ k σ) (d : D P Γ m T) :
    Red (dev (tr k σ m)) (tr k σ (dev m)) := by
  induction m generalizing Γ Δ k σ T with
  | var i =>
    have e := (v.nf i).frozen (Par.id _).triangle.red
    rw [tr, dev, tr, e]
    exact .refl
  | sort => exact .refl
  | lam L b i j =>
    cases view d with
    | abs y w _ =>
      obtain ⟨_, x⟩ := domain w
      exact .lam (i v x) (j (v.upward x) y)
  | pi A B i j =>
    cases view d with
    | prod x y _ _ => exact .pi (i v x) (j (v.upward x) y)
  | app f a i j =>
    cases view d with
    | app x y _ =>
      have r := i v x
      have q := j v y
      have split : (∃ L b, f = lam L b) ∨ NonLam f := by
        cases f with
        | lam => exact .inl ⟨_, _, rfl⟩
        | _ => exact .inr (by intro _ _ e; cases e)
      rcases split with ⟨L, b, rfl⟩ | no
      · obtain ⟨_, _, e, _, t⟩ := Root.fromLam r
        change lam _ _ = lam _ _ at e
        cases e
        exact ((t.sub (single _)).trans (Root.arg _ q)).trans (plug _ _ _ _)
      · rw [tr, devApp no, tr]
        cases z : marked k f with
        | true =>
          rw [markedRed z (Par.id _).triangle.red]
          exact smartDev (v.commutes x y z) r q
        | false =>
          have u : NonLam (tr k σ f) := by
            cases f with
            | var => exact v.plain _ z
            | app g _ =>
              rw [tr, show marked k g = false from z]
              intro _ _ e; cases e
            | lam => exact (no rfl).elim
            | _ => intro _ _ e; cases e
          rw [show call false (tr k σ f) (tr k σ a) = app (tr k σ f) (tr k σ a) from rfl,
            devApp u]
          exact (Red.app r q).trans (fire _ _ _)

theorem fitsNF (h : Ordinary P Γ Δ k σ)
    (d : D P Γ m T) (n : NF m) : NF (tr k σ m) := by
  induction n generalizing Γ Δ k σ T with
  | var => exact h.nf _
  | sort => exact .sort
  | lam _ _ j l =>
    cases Uniqueness.view d with
    | abs y w _ =>
      obtain ⟨_, x⟩ := domain w
      exact .lam (j h x) (l (h.upward x) y)
  | pi _ _ j l =>
    cases Uniqueness.view d with
    | prod x y _ => exact .pi (j h x) (l (h.upward x) y)
  | @app f a _ _ p j l =>
    cases Uniqueness.view d with
    | app x y _ =>
      rw [tr]
      cases t : marked k f with
      | false =>
        refine .app (j h x) (l h y) ?_
        cases f with
        | var => exact h.plain _ t
        | lam => exact (p rfl).elim
        | app g _ =>
          rw [tr, show marked k g = false from t]
          intro _ _ e; cases e
        | _ => intro _ _ e; cases e
      | true =>
        apply SupplyReturn.plainCall (j h x) (l h y)
        intro L b eq
        exact split h x y t eq

end FrontierResearch.SortInputs
