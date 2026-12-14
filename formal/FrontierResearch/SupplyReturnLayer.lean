import FrontierResearch.SupplyReturnNormalize

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}

/-- Develop only redexes at a variable in the source. A pre-existing
    lambda is deliberately left untouched even in hidden assignments. -/
def direct : Tm S → Bool
  | var _ => true
  | _ => false

def layer (σ : Nat → Tm S) : Tm S → Tm S
  | var j => σ j
  | sort s => sort s
  | pi A B => pi (layer σ A) (layer (lift σ) B)
  | lam A b => lam (layer σ A) (layer (lift σ) b)
  | app f a => NormalReturn.call (direct f) (layer σ f) (layer σ a)

theorem layerRed (σ : Nat → Tm S) (m : Tm S) : Red (m.sub σ) (layer σ m) := by
  induction m generalizing σ with
  | var | sort => exact .refl
  | pi _ _ j k => exact .pi (j _) (k _)
  | lam _ _ j k => exact .lam (j _) (k _)
  | app _ _ j k => exact (Red.app (j _) (k _)).trans (NormalReturn.fire _ _ _)

theorem layerRen (m : Tm S) (vars : ∀ i, (σ i).ren ψ = τ (ρ i)) :
    (layer σ m).ren ψ = layer τ (m.ren ρ) := by
  induction m generalizing σ τ ρ ψ with
  | var => exact vars _
  | sort => rfl
  | app f a i j =>
    have h : direct (f.ren ρ) = direct f := by cases f <;> rfl
    simp only [layer, ren, ← i vars, ← j vars, h]
    cases direct f <;> cases layer σ f <;> first | rfl | exact ren_inst _ _ _
  | lam _ _ i j | pi _ _ i j =>
    have z : ∀ n, (lift σ n).ren (under ψ) = lift τ (under ρ n) := by
      rintro (_ | n)
      · rfl
      · simp only [lift, under, ← vars, ren_ren]
    simp only [layer, ren, i vars, j z]

theorem layerShift (σ : Nat → Tm S) (m : Tm S) :
    (layer σ m).ren Nat.succ = layer (lift σ) (m.ren Nat.succ) :=
  layerRen m (fun _ => rfl)

theorem layerSub (m : Tm S) (keep : ∀ i, NonLam (σ i) ∨ direct (δ i) = true)
    (args : ∀ i, Red ((σ i).sub ε) (layer τ (δ i))) :
    Red ((layer σ m).sub ε) (layer τ (m.sub δ)) := by
  induction m generalizing σ τ δ ε with
  | var => exact args _
  | sort => exact .refl
  | app f a i j =>
    rw [layer, sub, layer]
    by_cases h : direct f = true → direct (f.sub δ) = true
    · exact NormalReturn.callSub h (i keep args) (j keep args)
    have x : NonLam (layer σ f) := by
      cases f with
      | var t =>
        rcases keep t with u | u
        · exact u
        · exact (h (fun _ => u)).elim
      | _ => exact (h (by intro e; cases e)).elim
    have q : NormalReturn.call (direct f) (layer σ f) (layer σ a) =
        app (layer σ f) (layer σ a) := by
      generalize layer σ f = w at x ⊢
      cases w with
      | lam => exact (x rfl).elim
      | _ => cases direct f <;> rfl
    rw [q]
    exact (Red.app (i keep args) (j keep args)).trans (NormalReturn.fire _ _ _)
  | lam _ _ i j | pi _ _ i j =>
    have p : ∀ n, NonLam (lift σ n) ∨ direct (lift δ n) = true := by
      rintro (_ | n)
      · exact .inr rfl
      · rcases keep n with t | t
        · exact .inl (NonLam.ren t Nat.succ)
        · right; rw [lift]; cases eq : δ n <;> rw [eq] at t <;> first | rfl | cases t
    have u : ∀ n, Red ((lift σ n).sub (lift ε)) (layer (lift τ) (lift δ n)) := by
      rintro (_ | n)
      · exact .refl
      · rw [lift, sub_ren_succ, lift, ← layerShift]
        exact (args n).ren _
    first | exact .lam (i keep args) (j p u) | exact .pi (i keep args) (j p u)

theorem layerPlug (σ : Nat → Tm S) (B a : Tm S) :
    Red ((layer (lift σ) B).inst (layer σ a)) (layer σ (B.inst a)) := by
  apply layerSub
  · rintro (_ | i)
    · exact .inl (by intro _ _ eq; cases eq)
    · exact .inr rfl
  · rintro (_ | i)
    · exact .refl
    · change Red (((σ i).ren Nat.succ).inst _) (σ i)
      rw [inst_ren_succ]
      exact .refl

theorem layerMono (σ : Nat → Tm S) (h : Red m n) : Red (layer σ m) (layer σ n) := by
  induction h generalizing σ with
  | refl => exact .refl
  | trans _ _ i j => exact (i σ).trans (j σ)
  | beta => exact Red.beta.trans (layerPlug σ _ _)
  | pi _ _ i j => exact .pi (i _) (j _)
  | lam _ _ i j => exact .lam (i _) (j _)
  | @app f g a c r _ i j =>
    have keep : direct f = true → direct g = true := by
      cases f with
      | var => cases NF.var.frozen r; exact id
      | _ => intro eq; cases eq
    have h := NormalReturn.callSub (ε := var) (f := layer σ f) (a := layer σ a) keep
      (by rw [sub_id]; exact i σ) (by rw [sub_id]; exact j σ)
    rwa [sub_id] at h

end FrontierResearch.SupplyReturn
