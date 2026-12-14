import CaptureOpaque
import CaptureOpen

/-! Track what an arbitrary last substitution could contribute.
Below a binder only a nonnormal piece independent of the binder
can change when we discard the nonnormal images of that substitution. -/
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

open NormalTelescope (Rules ClosedSpecializes dummy)
open PredicateBinder (PairData Compare after)
open SingleChange (SomeSort)
open NeutralReflect (Covered)
open HeadDelivery (Reaches Call)
open TwoActual (Six)
variable {e : S} {I L v p₀ : Tm S} {lo : Nat}

inductive Trim : Nat → Tm S → Tm S → Prop where
  | same {i : Nat} {m : Tm S} : Trim i m m
  | hole {i : Nat} {m n : Tm S} : Avoid i m → ¬ NF m → Trim i m n
  | app {i : Nat} {f a g b : Tm S} : Trim i f g → Trim i a b → Trim i (app f a) (app g b)
  | pi {i : Nat} {A B C E : Tm S} : Trim i A C → Trim (i+1) B E → Trim i (pi A B) (pi C E)
  | lam {i : Nat} {A B C E : Tm S} : Trim i A C → Trim (i+1) B E → Trim i (lam A B) (lam C E)

theorem Trim.normal (h : Trim i m n) (x : NF m) : n = m := by
  induction h with
  | same => rfl
  | hole _ y => exact False.elim (y x)
  | app _ _ l k => cases x with | app a b _ => rw [l a, k b]
  | pi _ _ l k => cases x with | pi a b => rw [l a, k b]
  | lam _ _ l k => cases x with | lam a b => rw [l a, k b]

theorem Trim.bind (h : Trim i (Tm.lam A B) m) (k : Avoid i (Tm.lam A B) → NF (Tm.lam A B)) :
    ∃ C E, m = Tm.lam C E ∧ Trim i A C ∧ Trim (i+1) B E := by
  cases h with
  | same => exact ⟨_, _, rfl, .same, .same⟩
  | hole y u => exact False.elim (u (k y))
  | lam u v => exact ⟨_, _, rfl, u, v⟩

theorem Trim.product (h : Trim i (Tm.pi A B) m) (k : Avoid i (Tm.pi A B) → NF (Tm.pi A B)) :
    ∃ C E, m = Tm.pi C E ∧ Trim i A C ∧ Trim (i+1) B E := by
  cases h with
  | same => exact ⟨_, _, rfl, .same, .same⟩
  | hole y u => exact False.elim (u (k y))
  | pi u v => exact ⟨_, _, rfl, u, v⟩

theorem Trim.call (h : Trim i (Tm.app f a) m) (k : Avoid i (Tm.app f a) → NF (Tm.app f a)) :
    ∃ g b, m = Tm.app g b ∧ Trim i f g ∧ Trim i a b := by
  cases h with
  | same => exact ⟨_, _, rfl, .same, .same⟩
  | hole y u => exact False.elim (u (k y))
  | app u v => exact ⟨_, _, rfl, u, v⟩

theorem fixed (g : Tagged i m) (p : Passive σ) (k : ¬ Avoid j (σ i))
    (u : Trim j (m.sub σ) n) : n = m.sub σ := by
  have guard {m : Tm S} {i j σ} (p : Passive σ) (t : Tagged i m) (y : ¬ Avoid j (σ i)) :
      Avoid j (m.sub σ) → NF (m.sub σ) := fun q => (hidden t (Avoid.back y q)).1.sub p
  induction g generalizing j σ n with
  | var => exact u.normal (p _).1
  | sort => exact u.normal .sort
  | app x y l r =>
    obtain ⟨_, _, rfl, a, b⟩ := u.call (guard p (.app x y) k)
    rw [l p k a, r p k b]; rfl
  | lam z x y l r =>
    obtain ⟨_, _, rfl, a, b⟩ := u.bind (guard p (.lam z x y) k)
    rw [l p k a, r p.lifted (raised k) b]; rfl
  | pi x y l r =>
    obtain ⟨_, _, rfl, a, b⟩ := u.product (guard p (.pi x y) k)
    rw [l p k a, r p.lifted (raised k) b]; rfl

def Keep (i : Nat) (σ τ : Nat → Tm S) :=
  ∀ j, σ j = τ j ∨ (Avoid i (σ j) ∧ ¬ NF (σ j))

theorem Keep.up (x : Keep i σ τ) : Keep (i+1) (lift σ) (lift τ) := by
  rintro (_ | j)
  · exact .inl rfl
  · rw [lift, lift]
    rcases x j with h | ⟨h, g⟩
    · rw [h]; exact .inl rfl
    · refine .inr ⟨h.shift, fun n => g ?_⟩
      have z := n.ren Nat.pred
      rwa [Thin.lower] at z

theorem trim (x : Keep i σ τ) (m : Tm S) : Trim i (m.sub σ) (m.sub τ) := by
  induction m generalizing i σ τ with
  | var j =>
    rw [sub, sub]
    rcases x j with h | ⟨h, g⟩
    · rw [h]; exact .same
    · exact .hole h g
  | sort => exact .same
  | app _ _ k l => exact .app (k x) (l x)
  | lam _ _ k l => exact .lam (k x) (l x.up)
  | pi _ _ k l => exact .pi (k x) (l x.up)

theorem replace (σ : Nat → Tm S) :
    ∃ τ : Nat → Tm S, (∀ j, Made (τ j)) ∧ Keep 0 (lift σ) (lift τ) ∧
      ∀ v : Tm S, NF (v.sub σ) → v.sub τ = v.sub σ := by
  classical
  let τ := fun i => if NF (σ i) then σ i else var i
  refine ⟨τ, ?_, ?_, ?_⟩
  · intro i
    unfold τ
    split
    · exact .normal ‹_›
    · exact .var _
  · rintro (_ | j)
    · exact .inl rfl
    · rw [lift, lift]
      by_cases h : NF (σ j)
      · rw [show τ j = σ j from if_pos h]; exact .inl rfl
      · refine .inr ⟨protect _ (fun _ => Nat.succ_ne_zero _), fun n => h ?_⟩
        have z := n.ren Nat.pred
        rwa [Thin.lower] at z
  · suffices g : ∀ (v : Tm S) (σ τ : Nat → Tm S), (∀ i, NF (σ i) → τ i = σ i) →
        NF (v.sub σ) → v.sub τ = v.sub σ from
      fun v => g v σ τ (fun _ x => if_pos x)
    intro v σ τ w n
    induction v generalizing σ τ with
    | var => exact w _ n
    | sort => rfl
    | app _ _ l r => cases n with | app a b _ => rw [sub, l _ _ w a, r _ _ w b]; rfl
    | lam _ _ l r | pi _ _ l r =>
      have t : ∀ j, NF (lift σ j) → lift τ j = lift σ j := by
        rintro (_ | j) y
        · rfl
        · rw [lift] at y
          have z := y.ren Nat.pred
          rw [Thin.lower] at z
          rw [lift, lift, w _ z]
      cases n <;> rename_i a b <;> rw [sub, l _ _ w a, r _ _ t b] <;> rfl

end FrontierResearch.BinderCapture
