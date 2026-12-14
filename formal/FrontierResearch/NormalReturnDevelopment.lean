import FrontierResearch.NormalReturnShape
import FrontierResearch.Budget

namespace FrontierResearch.NormalReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A B T L b m n f g a c : Tm S} {s : S}
  {k l : Nat → Bool} {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat}

/-- Unmarked images are never lambdas. The first condition deals
    with bare occurrences, including marked ones. -/
structure Images (k : Nat → Bool) (σ : Nat → Tm S) : Prop where
  nf : ∀ i, NF (σ i)
  heads : ∀ i, k i = true → Ready (σ i)
  plain : ∀ i, k i = false → NonLam (σ i)

theorem Images.upward (h : Images k σ) : Images (up k) (lift σ) where
  nf := by
    rintro (_|i)
    · exact .var
    · exact (h.nf i).ren _
  heads := liftReady h.heads
  plain := by
    rintro (_|i) z
    · intro _ _ eq; cases eq
    · exact NonLam.ren (h.plain i z) _

theorem unmarked (h : Images k σ) (d : marked k f = false) (x : NonLam f) :
    NonLam (tr k σ f) := by
  cases f with
  | var => exact h.plain _ d
  | lam => exact (x rfl).elim
  | app g a =>
    rw [tr, show marked k g = false from d]
    intro _ _ eq; cases eq
  | _ => intro _ _ eq; cases eq

theorem devCall (r : Ready f) (x : Red (dev f) g) (y : Red (dev a) c) :
    Red (dev (call true f a)) (call true g c) := by
  cases f with
  | lam L b =>
    cases r with
    | stop q => exact (q rfl).elim
    | more _ u _ =>
      obtain ⟨_, _, rfl, _, t⟩ := Root.fromLam x
      rw [call, devInst u]
      exact (t.sub (single _)).trans (Root.arg _ y)
  | _ => exact (Red.app x y).trans (fire _ _ _)

theorem devApp (x : NonLam f) : dev (app f a) = app (dev f) (dev a) := by
  cases f with
  | lam => exact (x rfl).elim
  | _ => rfl

theorem develop (m : Tm S) (h : Images k σ) :
    Red (dev (tr k σ m)) (tr k σ (dev m)) := by
  induction m generalizing k σ with
  | var i =>
    have e := (h.nf i).frozen (Par.id _).triangle.red
    rw [tr, dev, tr, e]
    exact .refl
  | sort => exact .refl
  | lam _ _ i j => exact .lam (i h) (j h.upward)
  | pi _ _ i j => exact .pi (i h) (j h.upward)
  | app f a i j =>
    have split : (∃ L b, f = lam L b) ∨ NonLam f := by
      cases f with
      | lam => exact .inl ⟨_, _, rfl⟩
      | _ => exact .inr (by intro _ _ e; cases e)
    rcases split with ⟨L, b, rfl⟩ | no
    · obtain ⟨_, _, e, _, t⟩ := Root.fromLam (i h)
      change lam _ _ = lam _ _ at e
      cases e
      exact ((t.sub (single _)).trans (Root.arg _ (j h))).trans (plug _ _ _ _)
    · rw [tr, devApp no, tr]
      cases z : marked k f with
      | true =>
        have same := markedRed z (Par.id _).triangle.red
        rw [same]
        exact devCall (ready h.heads z) (i h) (j h)
      | false =>
        rw [show call false (tr k σ f) (tr k σ a) = app (tr k σ f) (tr k σ a) from rfl,
          devApp (unmarked h z no)]
        exact (Red.app (i h) (j h)).trans (fire _ _ _)

theorem advance (q : Nat) (m : Tm S) (h : Images k σ) :
    Red (Delay.advance q (tr k σ m)) (tr k σ (Delay.advance q m)) := by
  induction q generalizing m with
  | zero => exact .refl
  | succ q i => exact (Budget.mapRed q (develop m h)).trans (i (dev m))

/-- Translation of sufficiently many source developments lies
    below any given reduct, even if a marked call duplicates an input. -/
theorem cover (h : Images k σ) (d : Red (m.sub σ) n) :
    ∃ U, Red m U ∧ Red n (tr k σ U) := by
  obtain ⟨q, p⟩ := Parallel.count d
  exact ⟨_, Budget.later (Nat.zero_le q) m, (Delay.bound p).trans
    ((Budget.mapRed q (start k σ m)).trans (advance q m h))⟩

end FrontierResearch.NormalReturn
