import CaptureRaw

/-! Protecting a free variable at every abstraction. A mark is
an ordinary domain, with no new syntax or reduction rule. -/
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

def mark (i : Nat) : Tm S := pi (var i) (var (i+1))
def token (i : Nat) : Tm S := lam (var i) (var 0)

def Guarded (i : Nat) (A b : Tm S) :=
  A = var i ∨ A = mark i ∨ ∃ d, b = lam (mark (i+1)) d

inductive Tagged : Nat → Tm S → Prop where
  | var {i j : Nat} : Tagged i (var j)
  | sort {i : Nat} {s : S} : Tagged i (sort s)
  | app {i : Nat} {f a : Tm S} : Tagged i f → Tagged i a → Tagged i (app f a)
  | pi {i : Nat} {A B : Tm S} : Tagged i A → Tagged (i+1) B → Tagged i (pi A B)
  | lam {i : Nat} {A b : Tm S} : Guarded i A b → Tagged i A → Tagged (i+1) b → Tagged i (lam A b)

theorem markNF (i : Nat) : NF (mark i : Tm S) := .pi .var .var

theorem markSub (h : σ i = var j) : (mark i).sub σ = mark j := by
  simp only [mark, sub, lift, h, ren]

theorem markRen (h : ρ i = j) : (mark i : Tm S).ren ρ = mark j := by
  simp only [mark, ren, under, h]

theorem up (h : σ i = var j) : lift σ (i+1) = var (j+1) := by
  rw [lift, h]; rfl

theorem Guarded.sub (g : Guarded i A b) (h : σ i = var j) :
    Guarded j (A.sub σ) (b.sub (lift σ)) := by
  rcases g with rfl | rfl | ⟨_, rfl⟩
  · exact .inl h
  · exact .inr (.inl (markSub h))
  · exact .inr (.inr ⟨_, by rw [Tm.sub, markSub (up h)]⟩)

theorem Guarded.ren (g : Guarded i A b) (ρ : Nat → Nat) :
    Guarded (ρ i) (A.ren ρ) (b.ren (under ρ)) := by
  rcases g with rfl | rfl | ⟨_, rfl⟩
  · exact .inl rfl
  · exact .inr (.inl (markRen rfl))
  · exact .inr (.inr ⟨_, by rw [Tm.ren, markRen (show under ρ (i+1) = ρ i+1 from rfl)]⟩)

theorem Tagged.ren (g : Tagged i m) (ρ : Nat → Nat) : Tagged (ρ i) (m.ren ρ) := by
  induction g generalizing ρ with
  | var => exact .var
  | sort => exact .sort
  | app _ _ p q => exact .app (p _) (q _)
  | pi _ _ p q => exact .pi (p _) (q (under ρ))
  | lam h _ _ p q => exact .lam (h.ren _) (p _) (q (under ρ))

theorem Tagged.sub (g : Tagged i m) (h : σ i = Tm.var j) (v : ∀ n, Tagged j (σ n)) :
    Tagged j (m.sub σ) := by
  have raised {σ : Nat → Tm S} {j} (y : ∀ n, Tagged j (σ n)) : ∀ n, Tagged (j+1) (lift σ n) := by
    rintro (_ | k)
    · exact .var
    · exact (y k).ren Nat.succ
  induction g generalizing σ j with
  | var => exact v _
  | sort => exact .sort
  | app _ _ p q => exact .app (p h v) (q h v)
  | pi _ _ p q => exact .pi (p h v) (q (up h) (raised v))
  | lam y _ _ p q => exact .lam (y.sub h) (p h v) (q (up h) (raised v))

theorem Guarded.red (g : Guarded i A b) (l : Red A X) (w : Red b n) : Guarded i X n := by
  rcases g with rfl | rfl | ⟨_, rfl⟩
  · exact .inl (NF.var.frozen l)
  · exact .inr (.inl ((markNF _).frozen l))
  · obtain ⟨_, _, rfl, u, _⟩ := Root.fromLam w
    rw [(markNF _).frozen u]
    exact .inr (.inr ⟨_, rfl⟩)

theorem Tagged.red (g : Tagged i m) (l : Red m n) : Tagged i n := by
  induction l generalizing i with
  | refl => exact g
  | trans _ _ a b => exact b (a g)
  | beta =>
    cases g with
    | app f a =>
      cases f with
      | lam _ _ b =>
        exact b.sub (σ := Tm.single _) rfl (by rintro (_ | i); exact a; exact .var)
  | app _ _ a b => cases g with | app x y => exact .app (a x) (b y)
  | pi _ _ a b => cases g with | pi x y => exact .pi (a x) (b y)
  | lam l k a b => cases g with | lam h x y => exact .lam (h.red l k) (a x) (b y)

end FrontierResearch.BinderCapture
