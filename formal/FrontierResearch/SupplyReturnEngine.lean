import FrontierResearch.SupplyReturnNormalize

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}

/-- R derivations use the normalized local declarations. Ordinary
    typing of the same source may separately use the raw instances. -/
inductive Engine (P : Spec S) (Z Δ : List (Tm S)) (δ : Nat → Tm S) : Prop where
  | shape {k : Nat → Bool} : NormalReturn.Env P Z Δ k δ →
      NormalReturn.Images k δ → Engine P Z Δ δ
  | chain {k : Nat → Bool} {Ξ : List (Tm S)} : NormalReturn.ChainEnv P Z Δ k δ →
      NormalReturn.Ordinary P Z Ξ k δ → Engine P Z Δ δ
  | simple {i : Nat} {k : Nat → Bool} {Ξ : List (Tm S)} :
      Env i P Z Δ k δ → Ordinary i P Z Ξ k δ → (∀ j, NF (δ j)) → Engine P Z Δ δ

theorem startEngine (v : NF a) (x : R P Γ a A) (n : NF A) (y : R P Γ A (sort s))
    (t : Allowed a A) : Engine P (A :: Γ) Γ (single a) := by
  obtain ⟨_, c, h⟩ := t
  rcases h with g | g | ⟨_, g⟩
  · exact .shape (NormalReturn.singleEnv x g) (NormalReturn.singleImages v g)
  · cases n.frozen (g.normal.down c)
    exact .chain (NormalReturn.chainSingle x g y) (NormalReturn.singleOrdinary x v g)
  · cases n.frozen (g.nf.down c)
    exact .simple (oneEnv x ⟨g, _, y⟩)
      (oneOrdinary (Subject.sound x) g (.red .refl)) (singleNF v)

theorem Engine.extend (h : Engine P Z Δ δ) (x : R P Z E (sort s)) (n : NF E) :
    ∃ Y, Red (E.sub δ) Y ∧ NF Y ∧ R P Δ Y (sort s) ∧
      Engine P (E :: Z) (Y :: Δ) (lift δ) := by
  cases h with
  | shape g u =>
    have a := NormalReturn.typed x g
    exact ⟨_, NormalReturn.start _ _ _, readyNF u n, a, .shape (g.extend a) u.upward⟩
  | chain g u =>
    have a := (NormalReturn.chainTyped x g).1
    exact ⟨_, NormalReturn.start _ _ _, fitsNF u (Subject.sound x) n, a,
      .chain (g.extend a) (u.upward (Subject.sound x))⟩
  | @simple i k Ξ g u b =>
    have a := (Action.translate (action i) x g).1
    exact ⟨_, start i k _ _, NormalAt.all (normalAt i) u b (Subject.sound x) n, a,
      .simple (g.extend a) (u.extend (Subject.sound x)) (liftNF b)⟩

theorem Engine.subject (h : Engine P Z Δ δ) (d : R P Z m T) :
    ∃ V U, Red (m.sub δ) V ∧ R P Δ V U := by
  cases h with
  | shape g _ => exact ⟨_, _, NormalReturn.start _ _ _, NormalReturn.typed d g⟩
  | chain g _ => exact ⟨_, _, NormalReturn.start _ _ _, (NormalReturn.chainTyped d g).1⟩
  | @simple i k Ξ g _ _ => exact ⟨_, _, start i k _ _, (Action.translate (action i) d g).1⟩

end FrontierResearch.SupplyReturn
