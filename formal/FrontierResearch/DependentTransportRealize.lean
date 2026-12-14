import FrontierResearch.DependentTransportCall

namespace FrontierResearch.DependentTransport
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open SupplyReturn (layer layerDev layerPlug layerMono Reaches Allowed)

/-- The declaration need have only a sorted normal representative.
    No restriction on the supplied term beyond C089. -/
def Complete (P : Spec S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) :=
  ∀ {i T}, Lookup Z i T → Reaches P Γ (T.sub σ)

structure Realized (P : Spec S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  supply : Supply P Z Γ σ
  complete : Complete P Z Γ σ
  ordinary : MapTo P .ordinary Z Γ σ

theorem Realized.lookup (h : Realized P Z Γ σ) (l : Lookup Z i T) : Done P Γ (σ i) (T.sub σ) := by
  obtain ⟨_, _, r, n, u⟩ := h.complete l
  obtain ⟨_, x, c⟩ := h.supply.get l
  exact ⟨_, _, .refl, h.supply.nf i (RequestSupport.lookup l (Nat.le_refl _)).1, r, n,
    .reduce rfl x (n.down (c.trans (.red r))), .inr ⟨_, u⟩⟩

theorem Realized.extend (h : Realized P Z Γ σ) (a : D P Z A (sort s))
    (r : Red (A.sub σ) X) (n : NF X) (x : R P Γ X (sort s)) :
    Realized P (A :: Z) (X :: Γ) (lift σ) := by
  have v := h.supply.valid.extend x
  refine ⟨⟨v, ?_, ?_⟩, ?_, ⟨(valid (Subject.sound x)).extend (Subject.sound x), ?_⟩⟩
  · rintro (_ | j) l
    · exact .var
    · exact (h.supply.nf _ (Nat.lt_of_succ_lt_succ l)).ren _
  · intro i U l
    cases l with
    | zero => rw [sub_ren_succ]; exact ⟨_, .start x, .symm (.red (r.ren _))⟩
    | succ l =>
      obtain ⟨_, y, c⟩ := h.supply.get l
      rw [sub_ren_succ]; exact ⟨_, .wk y x, Spines.convRen c _⟩
  · intro i U l
    cases l with
    | zero => rw [sub_ren_succ]; exact ⟨_, _, r.ren _, n.ren _, .wk x x⟩
    | succ l => rw [sub_ren_succ]; exact weaken (h.complete l) x
  · intro i U l
    cases l with
    | zero =>
      rw [sub_ren_succ]
      exact .conv rfl (.start (Subject.sound x))
        (.wk (Regular.transport a h.ordinary) (Subject.sound x)) (.symm (.red (r.ren _)))
    | succ l => rw [sub_ren_succ]; exact .wk (h.ordinary.vars l) (Subject.sound x)

/-- Walk the source syntax only. Under a binder, first normalize
    its actual domain and use the new variable unchanged. -/
inductive Hit (P : Spec S) : List (Tm S) → (Nat → Tm S) → Tm S → Prop where
  | root {Γ : List (Tm S)} {σ : Nat → Tm S} {f a g v A B : Tm S} :
      Red (f.sub σ) g → Red (a.sub σ) v → Call P Γ g v A B →
      (¬ Done P Γ (app g v) (B.inst v)) → Hit P Γ σ (app f a)
  | left {Γ : List (Tm S)} {σ : Nat → Tm S} {f a : Tm S} :
      Hit P Γ σ f → Hit P Γ σ (app f a)
  | right {Γ : List (Tm S)} {σ : Nat → Tm S} {f a : Tm S} :
      Hit P Γ σ a → Hit P Γ σ (app f a)
  | annotation {Γ : List (Tm S)} {σ : Nat → Tm S} {A b m : Tm S} :
      (m = lam A b ∨ m = pi A b) → Hit P Γ σ A → Hit P Γ σ m
  | body {Γ : List (Tm S)} {σ : Nat → Tm S} {A b m X : Tm S} {s : S} :
      (m = lam A b ∨ m = pi A b) → Red (A.sub σ) X → NF X → R P Γ X (sort s) →
      Hit P (X :: Γ) (lift σ) b → Hit P Γ σ m


end FrontierResearch.DependentTransport
