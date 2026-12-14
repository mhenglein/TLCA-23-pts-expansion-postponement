import FrontierResearch.SupplyReturnFixed

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalReturn (marked)
open NormalTelescope (prod)

/-- Normality of the hereditary translation uses ordinary typing
    for the calls uncovered inside the body. -/
def NormalAt (i : Nat) (P : Spec S) :=
  ∀ {Γ Δ k σ f a A B}, Ordinary i P Γ Δ k σ → D P Γ f (pi A B) → D P Γ a A →
    marked k f = true → NF (tr i k σ f) → NF (tr i k σ a) →
    NF (fire i true (tr i k σ f) (tr i k σ a))

theorem liftNF (v : ∀ j, NF (σ j)) : ∀ j, NF (lift σ j) := by
  rintro (_ | j)
  · exact .var
  · exact (v _).ren _

theorem singleNF (v : NF a) : ∀ j, NF (single a j) := by
  rintro (_ | j)
  · exact v
  · exact .var

theorem NormalAt.all (h : NormalAt i P) (v : Ordinary i P Γ Δ k σ)
    (u : ∀ j, NF (σ j)) (d : D P Γ m T) (n : NF m) : NF (tr i k σ m) := by
  induction n generalizing Γ Δ k σ T with
  | var => exact u _
  | sort => exact .sort
  | lam _ _ j l =>
    cases Uniqueness.view d with
    | abs y w _ =>
      obtain ⟨_, x⟩ := domain w
      exact .lam (j v u x) (l (v.extend x) (liftNF u) y)
  | pi _ _ j l =>
    cases Uniqueness.view d with
    | prod x y _ => exact .pi (j v u x) (l (v.extend x) (liftNF u) y)
  | @app f a _ _ p j l =>
    cases Uniqueness.view d with
    | app x y _ =>
      rw [tr, walk]
      cases z : marked k f with
      | true => exact h v x y z (j v u x) (l v u y)
      | false =>
        rw [off]
        exact .app (j v u x) (l v u y) (unchanged v z p)

theorem normalAt (i : Nat) : NormalAt i P := by
  induction i with
  | zero =>
    intro Γ Δ k σ f a A B v x _ h _ _
    obtain ⟨_, w, t⟩ := spine v x h
    obtain ⟨_, _, _, eq, _⟩ := w.split t
    cases eq
  | succ i j =>
    intro Γ Δ k σ f a A B v x y h r q
    generalize eq : tr (i+1) k σ f = m at r ⊢
    cases m with
    | lam L b =>
      obtain ⟨u, _, d⟩ := v.underCall x y h eq
      cases r with
      | lam _ n => exact j.all u (singleNF q) d n
    | _ => exact .app r q (by intro _ _ e; cases e)

theorem noCall (n : NF b) (u : ¬ Demand.Uses 0 b) (v : NF a) : NF (b.inst a) := by
  apply NormalTelescope.passiveAt n (singleNF v)
  rintro (_ | j) h
  · exact (u h).elim
  · intro _ _ e; cases e

theorem plainCall (x : NF f) (y : NF a)
    (g : ∀ {L b}, f = lam L b → (¬ Demand.Uses 0 b) ∨ NonLam a) :
    NF (NormalReturn.call true f a) := by
  cases f with
  | lam L b =>
    cases x with
    | lam _ n =>
      rcases g rfl with u | v
      · exact noCall n u y
      · exact n.inst y v
  | _ => exact .app x y (by intro _ _ e; cases e)

theorem readyNF (h : NormalReturn.Images k σ) (n : NF m) :
    NF (NormalReturn.tr k σ m) := by
  induction n generalizing k σ with
  | var => exact h.nf _
  | sort => exact .sort
  | lam _ _ x y => exact .lam (x h) (y h.upward)
  | pi _ _ x y => exact .pi (x h) (y h.upward)
  | @app f a _ _ p x y =>
    rw [NormalReturn.tr]
    cases z : marked k f with
    | false => exact .app (x h) (y h) (NormalReturn.unmarked h z p)
    | true =>
      apply plainCall (x h) (y h)
      intro L b eq
      have t := NormalReturn.ready h.heads z
      rw [eq] at t
      cases t with
      | stop l => exact (l rfl).elim
      | more _ u _ => exact .inl u

end FrontierResearch.SupplyReturn
