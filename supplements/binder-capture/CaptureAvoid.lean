import CaptureMark

/-! A variable freshly bound around a normal template can occur in the
template but cannot occur freely inside any of its supplied values. -/
namespace FrontierResearch.BinderCapture
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

open ContextStep (sh)
open TwinStream (Head)
open NeutralReflect (Generated)

def Avoid (i : Nat) : Tm S → Prop
  | var j => j ≠ i
  | sort _ => True
  | app f a => Avoid i f ∧ Avoid i a
  | pi A B | lam A B => Avoid i A ∧ Avoid (i+1) B

theorem protect (m : Tm S) (e : ∀ j, ρ j ≠ i) : Avoid i (m.ren ρ) := by
  induction m generalizing ρ i with
  | var => exact e _
  | sort => exact trivial
  | app _ _ h k => exact ⟨h e, k e⟩
  | lam _ _ h k | pi _ _ h k =>
    refine ⟨h e, k (ρ := under ρ) (i := i+1) ?_⟩
    rintro (_ | j)
    · simp [under]
    · exact fun h => e j (Nat.succ.inj h)

theorem Avoid.shift (h : Avoid i m) : Avoid (i+1) (sh m) := by
  suffices v : ∀ {n : Tm S} {i j : Nat} {ρ}, Avoid i n →
      (∀ k, ρ k = j → k = i) → Avoid j (n.ren ρ) from
    v h (fun _ e => Nat.succ.inj e)
  intro n i j ρ z k
  induction n generalizing ρ i j with
  | var => exact fun g => z (k _ g)
  | sort => exact trivial
  | app _ _ l r => exact ⟨l z.1 k, r z.2 k⟩
  | lam _ _ l r | pi _ _ l r =>
    refine ⟨l z.1 k, r (ρ := under ρ) (j := j+1) z.2 ?_⟩
    rintro (_ | v) e
    · cases e
    · exact congrArg Nat.succ (k v (Nat.succ.inj e))

theorem visible (h : Guarded i A b) : ¬ Avoid i (lam A b) := by
  intro x
  rcases h with rfl | rfl | ⟨_, rfl⟩
  · exact x.1 rfl
  · exact x.1.1 rfl
  · exact x.2.1.1 rfl

theorem hidden (g : Tagged i m) (x : Avoid i m) : NF m ∧ NonLam m := by
  induction g with
  | var => exact ⟨.var, by intro _ _ k; cases k⟩
  | sort => exact ⟨.sort, by intro _ _ k; cases k⟩
  | app _ _ l r =>
    exact ⟨.app (l x.1).1 (r x.2).1 (l x.1).2, by intro _ _ k; cases k⟩
  | pi _ _ l r =>
    exact ⟨.pi (l x.1).1 (r x.2).1, by intro _ _ k; cases k⟩
  | lam h => exact False.elim (visible h x)

def Apart (i : Nat) (σ : Nat → Tm S) := ∀ j, Avoid i (σ j) ∨ ∃ k, σ j = var k

theorem fresh (σ : Nat → Tm S) : Apart 0 (lift σ) := by
  rintro (_ | i)
  · exact .inr ⟨_, rfl⟩
  · exact .inl (protect _ (ρ := Nat.succ) (fun _ => Nat.succ_ne_zero _))

theorem Apart.up (v : Apart i σ) : Apart (i+1) (lift σ) := by
  rintro (_ | j)
  · exact .inr ⟨_, rfl⟩
  · rcases v j with h | ⟨_, u⟩
    · exact .inl h.shift
    · rw [lift, u]; exact .inr ⟨_, rfl⟩

end FrontierResearch.BinderCapture
