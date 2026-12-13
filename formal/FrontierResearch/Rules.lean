/- The six common PTS rules, with explicit choices of conversion and final step.
   Contexts are newest first. Index zero denotes the most recent declaration. -/
namespace FrontierResearch
universe u

structure Spec (S : Type u) where
  ax : S → S → Prop
  rule : S → S → S → Prop

inductive Tm (S : Type u) where
  | var (n : Nat)
  | sort (s : S)
  | app (f a : Tm S)
  | lam (A b : Tm S)
  | pi (A B : Tm S)

variable {S : Type u}
namespace Tm

def under (ρ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => ρ n + 1

def ren (ρ : Nat → Nat) : Tm S → Tm S
  | var n => var (ρ n)
  | sort s => sort s
  | app f a => app (ren ρ f) (ren ρ a)
  | lam A b => lam (ren ρ A) (ren (under ρ) b)
  | pi A B => pi (ren ρ A) (ren (under ρ) B)

def lift (σ : Nat → Tm S) : Nat → Tm S
  | 0 => var 0
  | n+1 => ren Nat.succ (σ n)

def sub (σ : Nat → Tm S) : Tm S → Tm S
  | var n => σ n
  | sort s => sort s
  | app f a => app (sub σ f) (sub σ a)
  | lam A b => lam (sub σ A) (sub (lift σ) b)
  | pi A B => pi (sub σ A) (sub (lift σ) B)

def single (a : Tm S) : Nat → Tm S
  | 0 => a
  | n+1 => var n

def inst (b a : Tm S) := b.sub (single a)
end Tm

open Tm

/-- Reflexive transitive compatible closure of β. -/
inductive Red : Tm S → Tm S → Prop
  | refl {t} : Red t t
  | trans {t u v} : Red t u → Red u v → Red t v
  | beta {A b a} : Red (app (lam A b) a) (b.inst a)
  | app {f g a b} : Red f g → Red a b → Red (app f a) (app g b)
  | lam {A C b d} : Red A C → Red b d → Red (lam A b) (lam C d)
  | pi {A C B D} : Red A C → Red B D → Red (pi A B) (pi C D)

inductive Conv : Tm S → Tm S → Prop
  | red {a b} : Red a b → Conv a b
  | symm {a b} : Conv a b → Conv b a
  | trans {a b c} : Conv a b → Conv b c → Conv a c

inductive Mode where
  | ordinary
  | only

inductive Has (P : Spec S) (k : Mode) : List (Tm S) → Tm S → Tm S → Prop
  | ax {s t} : P.ax s t → Has P k [] (sort s) (sort t)
  | start {Γ A s} : Has P k Γ A (sort s) → Has P k (A :: Γ) (var 0) (A.ren Nat.succ)
  | wk {Γ m T A s} : Has P k Γ m T → Has P k Γ A (sort s) →
      Has P k (A :: Γ) (m.ren Nat.succ) (T.ren Nat.succ)
  | prod {Γ A B s t u} : Has P k Γ A (sort s) → Has P k (A :: Γ) B (sort t) →
      P.rule s t u → Has P k Γ (pi A B) (sort u)
  | abs {Γ A b B s} : Has P k (A :: Γ) b B → Has P k Γ (pi A B) (sort s) →
      Has P k Γ (lam A b) (pi A B)
  | app {Γ f a A B} : Has P k Γ f (pi A B) → Has P k Γ a A →
      Has P k Γ (app f a) (B.inst a)
  | conv {Γ m B A s} : k = .ordinary → Has P k Γ m B → Has P k Γ A (sort s) →
      Conv B A → Has P k Γ m A
  | reduce {Γ m A B} : k = .only → Has P k Γ m A → Red A B → Has P k Γ m B

abbrev D (P : Spec S) := Has P .ordinary
abbrev R (P : Spec S) := Has P .only

def Printed (P : Spec S) (Γ : List (Tm S)) (m A : Tm S) :=
  R P Γ m A ∨ ∃ B s, R P Γ m B ∧ R P Γ B (sort s) ∧ Red B A

def Final (P : Spec S) (Γ : List (Tm S)) (m A : Tm S) :=
  R P Γ m A ∨ ∃ B s, R P Γ m B ∧ R P Γ A (sort s) ∧ Red A B

def EP (P : Spec S) := ∀ Γ m A, D P Γ m A → Final P Γ m A

theorem Rules.printed_iff {P : Spec S} {Γ m A} : Printed P Γ m A ↔ R P Γ m A := by
  constructor
  · rintro (h | ⟨_, _, h, _, r⟩)
    · exact h
    · exact .reduce rfl h r
  · exact Or.inl

theorem Red.fromSort {s : S} {t} (h : Red (sort s) t) : t = sort s := by
  generalize e : sort s = v at h
  rw [← e]
  induction h with
  | refl => exact e.symm
  | trans _ _ ih jh => exact jh (ih e).symm
  | _ => cases e

end FrontierResearch
