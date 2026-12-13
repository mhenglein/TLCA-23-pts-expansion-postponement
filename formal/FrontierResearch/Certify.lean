import FrontierResearch.Loop

/-! A small certificate checker for R over ★:★. Only soundness is needed.
    All positive tests below are reduced in the kernel. -/
namespace FrontierResearch.Certify
open Loop Tm Regular
open Delay (P)
local notation "Ty" => Tm Unit

private def lookup : List Ty → Nat → Option Ty
  | [], _ => none
  | A :: _, 0 => some (A.ren Nat.succ)
  | _ :: Γ, i+1 => (lookup Γ i).map (ren Nat.succ)

private def same : Ty → Ty → Bool
  | var i, var j => i == j
  | sort _, sort _ => true
  | pi A B, pi X Y | lam A B, lam X Y | app A B, app X Y => same A X && same B Y
  | _, _ => false

/-- Weak head reduction for exposing a function type. -/
private def head : Nat → Ty → Ty
  | 0, m => m
  | k+1, app f a =>
    match head k f with
    | lam _ b => head k (b.inst a)
    | g => app g a
  | _+1, m => m

private def norm : Nat → Ty → Ty
  | 0, m => m
  | k+1, m =>
    match head (k+1) m with
    | app f a => app (norm k f) (norm k a)
    | lam A b => lam (norm k A) (norm k b)
    | pi A B => pi (norm k A) (norm k B)
    | x => x

private def agree (k : Nat) (A X : Ty) := same A X || same (norm k A) (norm k X)

/-- At abstraction check both the domain and the actual inferred codomain.
    At application join only the two domains. Never expand. -/
def check : Nat → List Ty → Ty → Option Ty
  | 0, _, _ => none
  | _+1, Γ, var i => lookup Γ i
  | _+1, _, sort _ => some s
  | k+1, Γ, pi A B => do
    let p ← check k Γ A
    guard (same (head k p) s)
    let q ← check k (A :: Γ) B
    guard (same (head k q) s)
    return s
  | k+1, Γ, lam A b => do
    let p ← check k Γ A
    guard (same (head k p) s)
    let B ← check k (A :: Γ) b
    let q ← check k (A :: Γ) B
    guard (same (head k q) s)
    return pi A B
  | k+1, Γ, app f a => do
    let t ← check k Γ f
    let pi A B := head k t | none
    let X ← check k Γ a
    guard (agree k A X)
    return B.inst a

def accepts (k : Nat) (m : Ty) : Bool :=
  match check k [] m with
  | none => false
  | some T => same (head k T) s

private theorem lookup_ok {Γ : List Ty} {i T} (p : lookup Γ i = some T) :
    Lookup Γ i T := by
  induction Γ generalizing i T with
  | nil => cases i <;> cases p
  | cons A Γ ih =>
    cases i with
    | zero => cases p; exact .zero
    | succ j =>
      simp only [lookup, Option.map_eq_some_iff] at p
      obtain ⟨_, q, rfl⟩ := p
      exact .succ (ih q)

private theorem same_ok {a b : Ty} (p : same a b = true) : a = b := by
  induction a generalizing b <;> cases b <;>
    simp only [same, Bool.and_eq_true, beq_iff_eq] at p <;>
    first | contradiction | rfl | (cases p; rfl) | (obtain ⟨h,k⟩ := p; congr 1 <;> solve_by_elim)

private theorem head_ok (k : Nat) (m : Ty) : Red m (head k m) := by
  induction k generalizing m with
  | zero => exact .refl
  | succ k ih =>
    cases m with
    | app f a =>
      apply Red.trans (.app (ih f) (Red.refl (t := a)))
      rw [head]
      cases head k f with
      | lam A b => exact .trans .beta (ih _)
      | _ => exact .refl
    | _ => exact .refl

private theorem norm_ok (k : Nat) (m : Ty) : Red m (norm k m) := by
  induction k generalizing m with
  | zero => exact .refl
  | succ k ih =>
    apply Red.trans (head_ok (k+1) m)
    rw [norm]
    cases head (k+1) m with
    | app => exact .app (ih _) (ih _)
    | pi => exact .pi (ih _) (ih _)
    | lam => exact .lam (ih _) (ih _)
    | _ => exact .refl

private theorem join_ok {k : Nat} {A X : Ty} (p : agree k A X = true) :
    ∃ Y, Red A Y ∧ Red X Y := by
  rcases Bool.or_eq_true_iff.mp p with q | q
  · cases same_ok q; exact ⟨_, .refl, .refl⟩
  · exact ⟨_, norm_ok k A, (same_ok q).symm ▸ norm_ok k X⟩

private theorem sorted {Γ : List Ty} {m T k} (g : R P Γ m T)
    (q : same (head k T) s = true) : R P Γ m s :=
  .reduce rfl g (same_ok q ▸ head_ok k T)

private theorem run {α β : Type} {m : Option α} {f : α → Option β} {x}
    (q : (m >>= f) = some x) : ∃ y, m = some y ∧ f y = some x :=
  Option.bind_eq_some_iff.mp q

private theorem requireTrue {p : Bool} {u} (q : (guard p : Option Unit) = some u) :
    p = true := by
  cases p <;> first | rfl | cases q

theorem sound {Γ : List Ty} {m T k} (v : Valid P .only Γ) (h : check k Γ m = some T) :
    R P Γ m T := by
  induction k generalizing Γ m T with
  | zero => cases h
  | succ k ih =>
    cases m with
    | var i => exact v.vars (lookup_ok h)
    | sort => cases h; exact v.sorts trivial
    | pi A B =>
      rw [check] at h
      obtain ⟨_, a, h⟩ := run h
      obtain ⟨_, p, h⟩ := run h
      have ha := sorted (ih v a) (requireTrue p)
      obtain ⟨_, b, h⟩ := run h
      obtain ⟨_, q, h⟩ := run h
      cases h
      exact .prod ha (sorted (ih (v.extend ha) b) (requireTrue q)) trivial
    | lam A b =>
      rw [check] at h
      obtain ⟨_, a, h⟩ := run h
      obtain ⟨_, p, h⟩ := run h
      have ha := sorted (ih v a) (requireTrue p)
      obtain ⟨_, body, h⟩ := run h
      obtain ⟨_, t, h⟩ := run h
      obtain ⟨_, q, h⟩ := run h
      cases h
      have w := v.extend ha
      exact .abs (s := ()) (ih w body) (.prod ha (sorted (ih w t) (requireTrue q)) trivial)
    | app f a =>
      rw [check] at h
      obtain ⟨t, g, h⟩ := run h
      have hf := Has.reduce rfl (ih v g) (head_ok k t)
      cases e : head k t <;> rw [e] at h <;> try cases h
      rw [e] at hf
      obtain ⟨_, y, h⟩ := run h
      obtain ⟨_, p, h⟩ := run h
      cases h
      obtain ⟨_, l, r⟩ := join_ok (requireTrue p)
      exact .app (.reduce rfl hf (.pi l .refl)) (.reduce rfl (ih v y) r)

theorem certificate {m : Ty} {k} (p : accepts k m = true) : R P [] m s := by
  unfold accepts at p
  cases h : check k [] m <;> rw [h] at p
  · cases p
  · exact sorted (sound ⟨fun x => .ax x, fun x => by cases x⟩ h) p

theorem witness : accepts 28 seed = true := by rfl
theorem typed : R P [] seed s := certificate witness

/-- Reject applying the sort as a function. The rejection is confirmed
    separately from ordinary generation, for every proposed target. -/
theorem negative : check 28 [] (app s s) = none ∧ ∀ T, ¬ D P [] (app s s) T := by
  refine ⟨rfl, ?_⟩
  intro T bad
  cases Uniqueness.view bad with
  | app f _ _ =>
    cases Uniqueness.view f with
    | ax _ c =>
      obtain ⟨_, p, q⟩ := c.join
      obtain ⟨_, _, rfl, _, _⟩ := q.pi_inv
      cases p.fromSort

end FrontierResearch.Certify
