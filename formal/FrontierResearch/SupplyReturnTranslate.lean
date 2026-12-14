import FrontierResearch.SupplyReturnChange

namespace FrontierResearch.SupplyReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalReturn (one up marked markedRen)

/-- Process a source spine from left to right. -/
def walk (op : Bool → Tm S → Tm S → Tm S) (k : Nat → Bool) (σ : Nat → Tm S) :
    Tm S → Tm S
  | var i => σ i
  | sort s => sort s
  | lam A b => lam (walk op k σ A) (walk op (up k) (lift σ) b)
  | pi A B => pi (walk op k σ A) (walk op (up k) (lift σ) B)
  | app f a => op (marked k f) (walk op k σ f) (walk op k σ a)

/-- A contraction can reveal calls of its parameter. Mark that
    parameter alone in the body, decreasing the input depth. -/
def fire : Nat → Bool → Tm S → Tm S → Tm S
  | 0, _, f, a => app f a
  | i+1, true, lam _ b, a => walk (fire i) one (single a) b
  | _+1, _, f, a => app f a

abbrev tr (i : Nat) (k : Nat → Bool) (σ : Nat → Tm S) (m : Tm S) :=
  walk (fire i) k σ m

theorem off (i : Nat) (f a : Tm S) : fire i false f a = app f a := by
  cases i <;> rfl

theorem contract (i : Nat) (L b a : Tm S) :
    fire (i+1) true (lam L b) a = tr i one (single a) b := rfl

theorem walkRed {op : Bool → Tm S → Tm S → Tm S}
    (h : ∀ p f a, Red (app f a) (op p f a)) (k : Nat → Bool) (σ : Nat → Tm S) (m : Tm S) :
    Red (m.sub σ) (walk op k σ m) := by
  induction m generalizing k σ with
  | var | sort => exact .refl
  | lam _ _ x y => exact .lam (x _ _) (y _ _)
  | pi _ _ x y => exact .pi (x _ _) (y _ _)
  | app _ _ x y => exact (Red.app (x _ _) (y _ _)).trans (h _ _ _)

theorem fireRed (i : Nat) (p : Bool) (f a : Tm S) : Red (app f a) (fire i p f a) := by
  induction i generalizing p f a with
  | zero => exact .refl
  | succ i h =>
    cases p <;> cases f <;> first | exact .refl | exact Red.beta.trans (walkRed h _ _ _)

theorem start (i : Nat) (k : Nat → Bool) (σ : Nat → Tm S) (m : Tm S) :
    Red (m.sub σ) (tr i k σ m) := walkRed (fireRed i) k σ m

def Renames (i : Nat) (S : Type u) :=
  ∀ {k l : Nat → Bool} {σ τ : Nat → Tm S} {ρ ψ : Nat → Nat} (m : Tm S),
    (∀ j, k j = l (ρ j)) → (∀ j, (σ j).ren ψ = τ (ρ j)) →
    (tr i k σ m).ren ψ = tr i l τ (m.ren ρ)

theorem walkRen (h : ∀ (p : Bool) (f a : Tm S) ψ,
    (fire i p f a).ren ψ = fire i p (f.ren ψ) (a.ren ψ)) : Renames i S := by
  intro k l σ τ ρ ψ m marks vars
  induction m generalizing k l σ τ ρ ψ with
  | var j => exact vars j
  | sort => rfl
  | app f a x y =>
    simp only [tr, walk, h, ren, x marks vars, y marks vars, markedRen f marks]
  | lam _ _ x y | pi _ _ x y =>
    have t : ∀ n, up k n = up l (under ρ n) := by
      rintro (_ | n)
      · rfl
      · exact marks n
    have z : ∀ n, (lift σ n).ren (under ψ) = lift τ (under ρ n) := by
      rintro (_ | n)
      · rfl
      · simp only [lift, under, ← vars, ren_ren]
    simp only [tr, walk, ren, x marks vars, y t z]

theorem rename (i : Nat) : Renames i S := by
  induction i with
  | zero => exact walkRen (fun _ _ _ _ => rfl)
  | succ i j =>
    apply walkRen
    intro p f a ψ
    cases p <;> cases f <;> try rfl
    rw [ren, contract, contract]
    apply j (ρ := under ψ)
    · intro n; cases n <;> rfl
    · intro n; cases n <;> rfl

theorem shift (i : Nat) (k : Nat → Bool) (σ : Nat → Tm S) (m : Tm S) :
    sh (tr i k σ m) = tr i (up k) (lift σ) (sh m) :=
  rename i m (fun _ => rfl) (fun _ => rfl)

theorem weaken (i : Nat) (k : Nat → Bool) (σ : Nat → Tm S) (m : Tm S) :
    tr i k σ (sh m) = tr i (fun j => k (j+1)) (fun j => σ (j+1)) m := by
  have h := rename i m (k := fun j => k (j+1)) (l := k) (ρ := Nat.succ)
    (σ := fun j => σ (j+1)) (τ := σ) (ψ := id) (fun _ => rfl) (fun _ => Spines.renId _)
  rw [Spines.renId] at h
  exact h.symm

end FrontierResearch.SupplyReturn
