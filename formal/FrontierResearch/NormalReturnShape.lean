import FrontierResearch.NormalReturn
import FrontierResearch.ExtraArgument.Fixed.Normal

namespace FrontierResearch.NormalReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A B T L b m n f g a c : Tm S} {s : S}
  {k l : Nat → Bool} {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat}

open Demand (Uses)

/-- Every leading lambda that can be reached by supplying raw inputs
    has a normal annotation and never calls its own parameter. A
    non-lambda stops the test. The renamings allow open inputs. -/
inductive Ready : Tm S → Prop where
  | stop {m : Tm S} : NonLam m → Ready m
  | more {A b : Tm S} : NF A → (¬ Uses 0 b) →
      (∀ (ρ : Nat → Nat) (a : Tm S), Ready ((b.ren (under ρ)).inst a)) →
      Ready (lam A b)

theorem Ready.rename (h : Ready m) (ρ : Nat → Nat) : Ready (m.ren ρ) := by
  cases h with
  | stop d => exact .stop (NonLam.ren d ρ)
  | more x y z =>
    refine .more (x.ren ρ) ?_ ?_
    · intro h
      obtain ⟨_ | i, e, u⟩ := Demand.fromRen h
      · exact y u
      · cases e
    · intro ψ a
      rw [ren_ren]
      have eq : (fun i => under ψ (under ρ i)) = under (fun i => ψ (ρ i)) := by
        funext i; cases i <;> rfl
      rw [eq]
      exact z _ _

theorem Ready.next (h : Ready f) (a : Tm S) : Ready (call true f a) := by
  cases h with
  | stop d =>
    cases f with
    | lam => exact (d rfl).elim
    | _ => exact .stop (by intro _ _ e; cases e)
  | more _ _ z =>
    have eq : under id = id := by funext i; cases i <;> rfl
    simpa only [eq, Spines.renId, call] using z id a

/-- The translated variable-headed spines are the only sites at
    which a contraction is performed by the translation. -/
theorem ready (r : ∀ i, k i = true → Ready (σ i)) (x : marked k f = true) :
    Ready (tr k σ f) := by
  induction f with
  | var => exact r _ x
  | app f a i _ =>
    rw [tr, show marked k f = true from x]
    exact (i x).next _
  | _ => cases x

/-- A single lambda may use z any number of times away from a
    function position. Exclude returning z or a further lambda here. -/
theorem unary (v : NF L) (u : ¬ Uses 0 b) (l : NonLam b) (n : b ≠ var 0) :
    Ready (lam L b) := by
  refine .more v u ?_
  intro ρ a
  apply Ready.stop
  cases b with
  | var i =>
    cases i with
    | zero => exact (n rfl).elim
    | succ => intro _ _ h; cases h
  | lam => exact (l rfl).elim
  | _ => intro _ _ h; cases h

theorem liftReady (r : ∀ i, k i = true → Ready (σ i)) :
    ∀ i, up k i = true → Ready (lift σ i) := by
  rintro (_|i) h
  · cases h
  · exact (r i h).rename _

/-- Developing an instance commutes literally if no substituted
    variable with lambda image occurs as a function. -/
theorem devSub (m : Tm S) (σ : Nat → Tm S) (h : ∀ i, Uses i m → NonLam (σ i)) :
    dev (m.sub σ) = (dev m).sub (fun i => dev (σ i)) := by
  have up' (τ : Nat → Tm S) : lift (fun i => dev (τ i)) = fun i => dev (lift τ i) := by
    funext i
    cases i with
    | zero => rfl
    | succ => exact (Development.renames _ _).symm
  induction m generalizing σ with
  | var | sort => rfl
  | pi A b i j | lam A b i j =>
    have left := i σ (fun n y => h n (Or.inl y))
    have right := j (lift σ) (by
      rintro (_|n) w
      · intro _ _ e; cases e
      · exact NonLam.ren (h n (Or.inr w)) _)
    simp only [sub, dev, up', left, right]
  | app f a i j =>
    have x := i σ (fun n y => h n (Or.inr (Or.inl y)))
    have y := j σ (fun n w => h n (Or.inr (Or.inr w)))
    cases f with
    | lam L b =>
      have eq := (Tm.lam.inj x).2
      simp only [dev, sub, sub_inst, eq, y]
    | var n =>
      change dev (app (σ n) (a.sub σ)) = app (dev (σ n)) _
      cases e : σ n with
      | lam => exact (h n (Or.inl rfl) e).elim
      | _ => exact congrArg (Tm.app _) y
    | _ =>
      have eq := congr (congrArg Tm.app x) y
      exact eq

theorem devInst (h : ¬ Uses 0 b) (a : Tm S) :
    dev (b.inst a) = (dev b).inst (dev a) := by
  have eq : single (dev a) = fun i => dev (single a i) := by
    funext i; cases i <;> rfl
  rw [inst, inst, eq]
  apply devSub
  rintro (_|i) y
  · exact (h y).elim
  · intro _ _ e; cases e

end FrontierResearch.NormalReturn
