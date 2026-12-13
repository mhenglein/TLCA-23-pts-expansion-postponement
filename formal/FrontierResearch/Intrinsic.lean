import FrontierResearch.Binary

/- The binary presentation of Villatoro (2612.00215v1, Fig. 1).
   The expansion below follows Lemmas 3.1 and 3.2. Our common-reduct
   casts need only forward simulation from two saturated terms. -/
namespace FrontierResearch.Intrinsic
universe u
variable {S : Type u}

inductive Term (S : Type u) where
  | var : Nat → Term S
  | sort : S → Term S
  | pi : Term S → Term S → Term S
  | lam : Term S → Term S → Term S
  | app : Term S → Term S → Term S
  | keep : Term S → Term S → Term S

namespace Term
def ren (m : Term S) (ρ : Nat → Nat) : Term S :=
  match m with
  | var i => var (ρ i)
  | sort s => sort s
  | pi a b => pi (a.ren ρ) (b.ren (Tm.under ρ))
  | lam a b => lam (a.ren ρ) (b.ren (Tm.under ρ))
  | app f a => app (f.ren ρ) (a.ren ρ)
  | keep a b => keep (a.ren ρ) (b.ren ρ)

def extend (σ : Nat → Term S) : Nat → Term S
  | 0 => var 0
  | i+1 => (σ i).ren Nat.succ

def sub (m : Term S) (σ : Nat → Term S) : Term S :=
  match m with
  | var i => σ i
  | sort s => sort s
  | pi a b => pi (a.sub σ) (b.sub (extend σ))
  | lam a b => lam (a.sub σ) (b.sub (extend σ))
  | app f a => app (f.sub σ) (a.sub σ)
  | keep a b => keep (a.sub σ) (b.sub σ)

def single (m : Term S) : Nat → Term S
  | 0 => m
  | i+1 => var i

def inst (b a : Term S) := b.sub (single a)
end Term

open Term

inductive Moves : Term S → Term S → Prop
  | beta {A b a} : Moves (app (lam A b) a) (b.inst a)
  | drop {x y} : Moves (keep x y) x
  | fn {x y a} : Moves x y → Moves (app x a) (app y a)
  | arg {x y f} : Moves x y → Moves (app f x) (app f y)
  | ann {x y b} : Moves x y → Moves (lam x b) (lam y b)
  | body {x y A} : Moves x y → Moves (lam A x) (lam A y)
  | dom {x y B} : Moves x y → Moves (pi x B) (pi y B)
  | cod {x y A} : Moves x y → Moves (pi A x) (pi A y)
  | left {x y b} : Moves x y → Moves (keep x b) (keep y b)
  | right {x y a} : Moves x y → Moves (keep a x) (keep a y)

inductive Equal : Term S → Term S → Prop
  | refl {x} : Equal x x
  | step {x y} : Moves x y → Equal x y
  | symm {x y} : Equal x y → Equal y x
  | trans {x y z} : Equal x y → Equal y z → Equal x z

inductive Typed (P : Spec S) : List (Term S) → Term S → Term S → Prop
  | ax {s t} : P.ax s t → Typed P [] (sort s) (sort t)
  | start {Γ A s} : Typed P Γ A (sort s) → Typed P (A :: Γ) (var 0) (A.ren Nat.succ)
  | wk {Γ m T A s} : Typed P Γ m T → Typed P Γ A (sort s) →
      Typed P (A :: Γ) (m.ren Nat.succ) (T.ren Nat.succ)
  | prod {Γ A B s t u} : Typed P Γ A (sort s) → Typed P (A :: Γ) B (sort t) →
      P.rule s t u → Typed P Γ (pi A B) (sort u)
  | abs {Γ A b B s} : Typed P (A :: Γ) b B → Typed P Γ (pi A B) (sort s) →
      Typed P Γ (lam A b) (pi A B)
  | app {Γ f a A B} : Typed P Γ f (pi A B) → Typed P Γ a A → Typed P Γ (app f a) (B.inst a)
  | conv {Γ m A B s} : Typed P Γ m A → Typed P Γ B (sort s) → Equal A B → Typed P Γ m B
  | keep {Γ m A n B} : Typed P Γ m A → Typed P Γ n B → Typed P Γ (keep m n) A

/-- Only the subject instance of intrinsic strong normalization is used. -/
def Normalizes (P : Spec S) : Prop :=
  ∀ {Γ m T}, Typed P Γ m T → Acc (fun y x => Moves x y) m

def expand : Term S → Marks.Raw S
  | var i => .var i
  | sort s => .sort (some s)
  | pi a b => .pi (expand a) (expand b)
  | lam a b => .lam (expand a) (expand b)
  | app f a => .app (expand f) (expand a)
  | keep a b => Marks.keep (expand a) (expand b)

variable {x y z : Term S} {p q r : Marks.Raw S} {P : Spec S}

private theorem notBare (x : Term S) : expand x ≠ .sort none := by
  intro e; cases x <;> cases e

private theorem notPartial (x : Term S) (p : Marks.Raw S) :
    expand x ≠ .app (.sort none) p := by
  intro e
  cases x with
  | app f a => exact notBare f (Tm.app.inj e).1
  | _ => cases e

private theorem pair (F : Term S → Term S → Term S) {a b c d} (h : a = c) (k : b = d) :
    F a b = F c d := by rw [h, k]

theorem injective (e : expand x = expand y) : x = y := by
  induction x generalizing y with
  | var i => cases y <;> cases e; rfl
  | sort s => cases y <;> cases e; rfl
  | app f a i j =>
    cases y with
    | app g b => exact pair app (i (Tm.app.inj e).1) (j (Tm.app.inj e).2)
    | keep g b => exact (notPartial f _ (Tm.app.inj e).1).elim
    | _ => cases e
  | keep a b i j =>
    cases y with
    | app g d => exact (notPartial g _ (Tm.app.inj e.symm).1).elim
    | keep g d => exact pair keep (i (Tm.app.inj (Tm.app.inj e).1).2) (j (Tm.app.inj e).2)
    | _ => cases e
  | lam a b i j =>
    cases y with
    | lam => exact pair lam (i (Tm.lam.inj e).1) (j (Tm.lam.inj e).2)
    | _ => cases e
  | pi a b i j =>
    cases y with
    | pi => exact pair pi (i (Tm.pi.inj e).1) (j (Tm.pi.inj e).2)
    | _ => cases e

private theorem renames (x : Term S) (ρ : Nat → Nat) :
    expand (x.ren ρ) = (expand x).ren ρ := by
  induction x generalizing ρ <;> simp only [ren, expand, Marks.keep, Tm.ren, *]

private theorem substitutes (x : Term S) (σ : Nat → Term S) :
    expand (x.sub σ) = (expand x).sub (fun i => expand (σ i)) := by
  have e (σ : Nat → Term S) :
      (fun i => expand (extend σ i)) = Tm.lift (fun i => expand (σ i)) := by
    funext i; cases i with
    | zero => rfl
    | succ => exact renames _ _
  induction x generalizing σ <;> simp only [sub, expand, Marks.keep, Tm.sub, *]

theorem instanceEq (b a : Term S) :
    expand (b.inst a) = (expand b).inst (expand a) := by
  have e : (fun i => expand (single a i)) = Tm.single (expand a) := by
    funext i; cases i <;> rfl
  rw [inst, substitutes, e]; rfl


/-- Every raw successor of an expansion is the expansion of an
    intrinsic successor. No backwards simulation is required. -/
theorem reflect (h : Marks.Step (expand x) p) : ∃ y, Moves x y ∧ p = expand y := by
  induction x generalizing p with
  | var | sort => cases h
  | pi a b i j =>
    cases h with
    | dom t => obtain ⟨_, m, rfl⟩ := i t; exact ⟨_, .dom m, rfl⟩
    | cod t => obtain ⟨_, m, rfl⟩ := j t; exact ⟨_, .cod m, rfl⟩
  | lam a b i j =>
    cases h with
    | ann t => obtain ⟨_, m, rfl⟩ := i t; exact ⟨_, .ann m, rfl⟩
    | body t => obtain ⟨_, m, rfl⟩ := j t; exact ⟨_, .body m, rfl⟩
  | keep a b i j =>
    cases h with
    | drop => exact ⟨_, .drop, rfl⟩
    | fn t =>
      cases t with
      | fn v => cases v
      | arg v => obtain ⟨_, m, rfl⟩ := i v; exact ⟨_, .left m, rfl⟩
    | arg t => obtain ⟨_, m, rfl⟩ := j t; exact ⟨_, .right m, rfl⟩
  | app f a i j =>
    change Marks.Step (.app (expand f) (expand a)) p at h
    generalize e : expand f = g at h
    cases h with
    | beta =>
      cases f with
      | lam A b => cases e; exact ⟨_, .beta, (instanceEq b a).symm⟩
      | _ => cases e
    | drop => exact (notPartial f _ e).elim
    | fn t =>
      subst g
      obtain ⟨_, m, rfl⟩ := i t
      exact ⟨_, .fn m, rfl⟩
    | arg t =>
      subst g
      obtain ⟨_, m, rfl⟩ := j t
      exact ⟨_, .arg m, rfl⟩

private theorem reaches (h : Marks.Steps (expand x) p) : ∃ y, Equal x y ∧ p = expand y := by
  generalize e : expand x = q at h
  induction h generalizing x with
  | refl => exact ⟨_, .refl, e.symm⟩
  | cons h _ j =>
    obtain ⟨_, t, w⟩ := reflect (e.symm ▸ h)
    obtain ⟨_, u, rfl⟩ := j w.symm
    exact ⟨_, .trans (.step t) u, rfl⟩

theorem equality (a : Marks.Steps (expand x) p) (b : Marks.Steps (expand y) p) :
    Equal x y := by
  obtain ⟨_, m, rfl⟩ := reaches a
  obtain ⟨_, n, eq⟩ := reaches b
  cases injective eq
  exact .trans m (.symm n)

theorem strong (g : Acc (fun y x : Term S => Moves x y) x) : Marks.SN (expand x) := by
  induction g with
  | intro x _ i =>
    constructor; intro y e
    obtain ⟨_, t, rfl⟩ := reflect e
    exact i _ t

private theorem lists {Γ Δ : List (Term S)} (e : Γ.map expand = Δ.map expand) : Γ = Δ := by
  induction Γ generalizing Δ with
  | nil => cases Δ <;> cases e; rfl
  | cons _ _ i =>
    cases Δ with
    | nil => cases e
    | cons =>
      obtain ⟨g, k⟩ := List.cons.inj e
      rw [injective g, i k]

private theorem atSort {Γ : List (Marks.Raw S)} {s : S}
    (d : ∃ Δ m T, Γ = List.map expand Δ ∧ p = expand m ∧
       Tm.sort (some s) = expand T ∧ Typed P Δ m T) :
    ∃ Δ m, Γ = List.map expand Δ ∧ p = expand m ∧ Typed P Δ m (sort s) := by
  obtain ⟨Δ, m, T, rfl, rfl, k, g⟩ := d
  cases T <;> cases k; exact ⟨_, _, rfl, rfl, g⟩

private theorem atPi {Γ : List (Marks.Raw S)}
    (d : ∃ Δ m T, Γ = List.map expand Δ ∧ p = expand m ∧
       Tm.pi q r = expand T ∧ Typed P Δ m T) :
    ∃ Δ m A B, Γ = List.map expand Δ ∧ p = expand m ∧ q = expand A ∧
      r = expand B ∧ Typed P Δ m (pi A B) := by
  obtain ⟨Δ, m, T, rfl, rfl, k, g⟩ := d
  cases T <;> cases k; exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, g⟩

/-- The encoding is used only on whole derivations. A bare K or a
    partial K is never required to have an intrinsic type. -/
theorem parses {Γ : List (Marks.Raw S)} (h : Binary.HasK P Γ p q) :
    ∃ Δ m T, Γ = List.map expand Δ ∧ p = expand m ∧ q = expand T ∧ Typed P Δ m T := by
  induction h with
  | ax a => exact ⟨_, _, _, rfl, rfl, rfl, .ax a⟩
  | start _ i =>
    obtain ⟨_, _, rfl, rfl, g⟩ := atSort i
    exact ⟨_, _, _, rfl, rfl, (renames _ _).symm, .start g⟩
  | wk _ _ i j =>
    obtain ⟨_, _, _, rfl, rfl, rfl, g⟩ := i
    obtain ⟨_, _, e, rfl, a⟩ := atSort j
    cases lists e
    exact ⟨_, _, _, rfl, (renames _ _).symm, (renames _ _).symm, .wk g a⟩
  | prod _ _ r i j =>
    obtain ⟨Δ, A, rfl, rfl, a⟩ := atSort i
    obtain ⟨_, _, e, rfl, b⟩ := atSort j
    cases lists (Γ := A :: Δ) e
    exact ⟨_, _, _, rfl, rfl, rfl, .prod a b r⟩
  | abs _ _ i j =>
    obtain ⟨Δ, T, rfl, e, g⟩ := atSort j
    cases T with
    | pi A B =>
      cases e
      obtain ⟨_, _, U, e, rfl, k, b⟩ := i
      cases lists (Γ := A :: Δ) e
      cases injective k
      exact ⟨_, _, _, rfl, rfl, rfl, .abs b g⟩
    | _ => cases e
  | app _ _ i j =>
    obtain ⟨_, _, _, _, rfl, rfl, rfl, rfl, f⟩ := atPi i
    obtain ⟨_, _, _, e, rfl, k, a⟩ := j
    cases lists e
    cases injective k
    exact ⟨_, _, _, rfl, rfl, (instanceEq _ _).symm, .app f a⟩
  | cast _ _ a b i j =>
    obtain ⟨_, _, _, rfl, rfl, rfl, g⟩ := i
    obtain ⟨_, _, e, rfl, t⟩ := atSort j
    cases lists e
    exact ⟨_, _, _, rfl, rfl, rfl, .conv g t (equality a b)⟩
  | keep _ _ i j =>
    obtain ⟨_, _, _, rfl, rfl, rfl, m⟩ := i
    obtain ⟨_, _, _, e, rfl, rfl, n⟩ := j
    cases lists e
    exact ⟨_, _, _, rfl, rfl, rfl, .keep m n⟩

theorem transfer (sn : Normalizes P) : Binary.Normalizes P := by
  intro Γ m T h
  obtain ⟨_, _, _, _, rfl, _, d⟩ := parses h
  exact strong (sn d)

/-- No normalization assumption about an enlarged pure specification.
    The premise is the subject instance of binary marked normalization. -/
theorem postponement (sn : Normalizes P) : EP P :=
  Binary.postponement (transfer sn)

end FrontierResearch.Intrinsic
