import FrontierResearch.SupplyReturnNormal

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalReturn (one marked)
open NormalTelescope (prod)

theorem fitsNF (h : NormalReturn.Ordinary P Γ Δ k σ)
    (d : D P Γ m T) (n : NF m) : NF (NormalReturn.tr k σ m) := by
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
      rw [NormalReturn.tr]
      cases t : marked k f with
      | false =>
        refine .app (j h x) (l h y) ?_
        cases f with
        | var => exact h.plain _ t
        | lam => exact (p rfl).elim
        | app g _ =>
          rw [NormalReturn.tr, show marked k g = false from t]
          intro _ _ e; cases e
        | _ => intro _ _ e; cases e
      | true =>
        apply plainCall (j h x) (l h y)
        intro L b eq
        obtain ⟨_, v, c⟩ := NormalReturn.spine h x t
        obtain ⟨_, _, w, q, _⟩ := v.product c
        rw [eq] at w
        cases w with
        | first _ u _ => exact .inl u
        | rest c =>
          cases c with
          | leaf _ no => exact (no .refl).elim
          | step _ no _ =>
            have u := Subject.reduction (transport y h.map) (NormalReturn.start k σ a)
            exact .inr (NormalReturn.notLambda (SortWitness.transferPi no (.symm (.red q))) u)

/-- When the product starts normal, each admissible step reaches
    a normal codomain with the original sort. -/
theorem normalize (n : NF A) (x : R P Γ A (sort s))
    (d : R P (A :: Γ) B (sort t)) (b : NF B)
    (v : NF a) (y : R P Γ a U) (c : Conv U A) (h : Allowed a A) :
    ∃ V, Red (B.inst a) V ∧ NF V ∧ R P Γ V (sort t) := by
  have q := Has.reduce rfl y (n.down c)
  obtain ⟨T, g, r⟩ := h
  rcases r with u | w | ⟨i, w⟩
  · exact ⟨_, NormalReturn.start one (single a) B,
      readyNF (NormalReturn.singleImages v u) b, NormalReturn.typed d (NormalReturn.singleEnv q u)⟩
  · cases n.frozen (w.normal.down g)
    exact ⟨_, NormalReturn.start one (single a) B,
      fitsNF (NormalReturn.singleOrdinary q v w) (Subject.sound d) b,
      (NormalReturn.chainTyped d (NormalReturn.chainSingle q w x)).1⟩
  · cases n.frozen (w.nf.down g)
    exact ⟨_, start i one (single a) B,
      NormalAt.all (normalAt i) (oneOrdinary (Subject.sound q) w (.red .refl))
        (singleNF v) (Subject.sound d) b,
      (Action.translate (action i) d (oneEnv q ⟨w, _, x⟩)).1⟩

end FrontierResearch.SupplyReturn
