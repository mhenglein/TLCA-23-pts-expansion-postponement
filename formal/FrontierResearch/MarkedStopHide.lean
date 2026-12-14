import FrontierResearch.DeferredSortTest
import FrontierResearch.Budget

namespace FrontierResearch.MarkedStop
open Tm
universe u
variable {S : Type u} {a b m n A B X Y Z T U V : Tm S}
  {σ τ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}

def mark (i : Nat) : Tm S := app (var (i+1)) (var 0)

/-- Replace any application of a distinguished free variable by
    arbitrary syntax. It can survive neither as a variable nor as
    an application of a different variable to that variable. -/
inductive Hide : Nat → Tm S → Tm S → Prop
  | var {i j : _} : Hide i (var j) (var j)
  | sort {i s : _} : Hide i (sort s) (sort s)
  | app {i f g a b : _} : Hide i f g → Hide i a b → Hide i (app f a) (app g b)
  | lam {i A X b c : _} : Hide i A X → Hide (i+1) b c → Hide i (lam A b) (lam X c)
  | pi {i A X B Y : _} : Hide i A X → Hide (i+1) B Y → Hide i (pi A B) (pi X Y)
  | hit {i a b : _} : Hide i (app (var i) a) b

theorem Hide.same (m : Tm S) : Hide i m m := by
  induction m generalizing i with
  | var => exact .var
  | sort => exact .sort
  | app _ _ l r => exact .app l r
  | lam _ _ l r => exact .lam l r
  | pi _ _ l r => exact .pi l r

theorem Hide.rename (h : Hide i T U) (ρ : Nat → Nat) : Hide (ρ i) (T.ren ρ) (U.ren ρ) := by
  induction h generalizing ρ with
  | var => exact .var
  | sort => exact .sort
  | app _ _ l r => exact .app (l _) (r _)
  | lam _ _ l r => exact .lam (l _) (r (under ρ))
  | pi _ _ l r => exact .pi (l _) (r (under ρ))
  | hit => exact .hit

theorem Hide.sub (h : Hide i T U) (v : σ i = Tm.var j)
    (w : ∀ k, Hide j (σ k) (τ k)) : Hide j (T.sub σ) (U.sub τ) := by
  have up : ∀ {σ τ : Nat → Tm S} {j}, (∀ k, Hide j (σ k) (τ k)) →
      ∀ k, Hide (j+1) (lift σ k) (lift τ k) := by
    rintro σ τ j e (_|k)
    · exact .var
    exact (e k).rename Nat.succ
  induction h generalizing σ τ j with
  | var => exact w _
  | sort => exact .sort
  | app _ _ l r => exact .app (l v w) (r v w)
  | lam _ _ l r => exact .lam (l v w) (r (by rw [lift,v]; rfl) (up w))
  | pi _ _ l r => exact .pi (l v w) (r (by rw [lift,v]; rfl) (up w))
  | hit => simp only [Tm.sub,v]; exact .hit

theorem Hide.inst (h : Hide (i+1) T U) (r : Hide i a b) : Hide i (T.inst a) (U.inst b) := by
  apply h.sub (σ := single a) (τ := single b) rfl
  rintro (_|k)
  · exact r
  exact .var

private theorem cross (h : Hide i T U) (p : Par T X) :
    ∃ Y, Hide i X Y ∧ Red U Y := by
  induction h generalizing X with
  | var => cases p; exact ⟨_, .var, .refl⟩
  | sort => cases p; exact ⟨_, .sort, .refl⟩
  | pi _ _ l r =>
    cases p with
    | pi a b =>
      obtain ⟨_,g,x⟩ := l a
      obtain ⟨_,d,y⟩ := r b
      exact ⟨_, .pi g d, .pi x y⟩
  | lam _ _ l r =>
    cases p with
    | lam a b =>
      obtain ⟨_,g,x⟩ := l a
      obtain ⟨_,d,y⟩ := r b
      exact ⟨_, .lam g d, .lam x y⟩
  | app _ _ l r =>
    cases p with
    | app a b =>
      obtain ⟨_,g,x⟩ := l a
      obtain ⟨_,d,y⟩ := r b
      exact ⟨_, .app g d, .app x y⟩
    | beta a b =>
      obtain ⟨_,g,x⟩ := l (.lam (.id _) a)
      obtain ⟨_,d,y⟩ := r b
      cases g with
      | lam _ u => exact ⟨_,u.inst d,(Red.app x y).trans .beta⟩
  | hit =>
    cases p with
    | app a _ => cases a; exact ⟨_,.hit,.refl⟩

theorem Hide.erased (h : Hide 0 T U) (r : Red T (mark i)) : Red U (mark i) := by
  have w := r.preserve (Q := fun x => ∃ y, Hide 0 x y ∧ Red U y) (by
    rintro _ _ ⟨_,g,d⟩ p
    obtain ⟨_,c,v⟩ := cross g p
    exact ⟨_,c,d.trans v⟩) ⟨_,h,.refl⟩
  obtain ⟨_,g,d⟩ := w
  cases g with
  | app a b => cases a; cases b; exact d

/-- Project through hiding without prescribing a particular normal form. -/
theorem Hide.projectThrough (h : Hide i T U) (r : Red T V) :
    ∃ W, Hide i V W ∧ Red U W :=
  r.preserve (Q := fun x => ∃ y, Hide i x y ∧ Red U y) (by
    rintro _ _ ⟨_,g,d⟩ p
    obtain ⟨_,c,v⟩ := cross g p
    exact ⟨_,c,d.trans v⟩) ⟨_,h,.refl⟩

end FrontierResearch.MarkedStop
