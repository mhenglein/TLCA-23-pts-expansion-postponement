import FrontierResearch.TwinStream
import FrontierResearch.Certify

namespace FrontierResearch.TwinTest
open Tm Regular Loop TwinStream
open Delay (P)
variable {f g m n a x y c h z : Term}

def same (x : Term) := pow (arr x x)
def split (x : Term) := pow (arr x (same x))
def operator (b : Bool) := lam s (if b then split (var 0) else same (var 0))

/-- This places f under three binders. We use a closed operator or
    index 3, the parameter immediately outside the three binders. -/
def handler (f : Term) :=
  lam U (lam (app (sigma (var 0)) delta)
    (lam (diag (var 1)) (app f (call (var 0) (var 1)))))

def C : Nat → Term
  | 0 => lemmaH
  | i+1 => step (C i)

def H (b : Bool) : Nat → Term
  | 0 => handler (operator b)
  | i+1 => plus (H b i)

def stage (b : Bool) (i : Nat) := call (C i) (H b i)
abbrev W := stage true
abbrev Z := stage false

private theorem template : R P [arr s s] (call lemmaH (handler (var 3))) s := by
  have a : R P [] s s := .ax trivial
  have p : R P [] (arr s s) s := .prod a (.wk a a) trivial
  apply Certify.sound (k := 31) (valid (Has.start p))
  rfl

theorem seed (b : Bool) : R P [] (stage b 0) s := by
  have p : R P [] (operator b) (arr s s) := by
    apply Certify.sound (k := 10) ⟨fun h => .ax h, fun h => by cases h⟩
    cases b <;> rfl
  have v := instantiate template p
  cases b <;> exact v

private theorem left (i : Nat) (p h : Term) :
    Head (app (app (C i) p) h) (app (app h omega) (plus h)) := by
  induction i generalizing p with
  | zero => exact .cons (.left .root) (.cons .root .nil)
  | succ i ih =>
    refine .cons (.left .root) ?_
    change Head (app (app (((C i).ren Nat.succ).inst p) _) h) _
    rw [inst_ren_succ]
    exact ih _

private theorem right (b : Bool) (i : Nat) (x y c : Term) :
    Head (app (app (app (H b i) x) y) c) (app (operator b) (call c y)) := by
  induction i generalizing x with
  | zero =>
    refine .cons (.left (.left .root)) (.cons (.left .root) (.cons .root ?_))
    cases b
    · change Head (app (operator false) (app (app (app c delta) ((y.ren Nat.succ).inst c)) (step c))) _
      rw [inst_ren_succ]; exact .nil
    · change Head (app (operator true) (app (app (app c delta) ((y.ren Nat.succ).inst c)) (step c))) _
      rw [inst_ren_succ]; exact .nil
  | succ i ih =>
    refine .cons (.left (.left .root)) ?_
    change Head (app (app (app (((H b i).ren Nat.succ).inst x) _) y) c) _
    rw [inst_ren_succ]
    exact ih _

private theorem arrow (f g a : Term) : (arr f g).inst a = arr (f.inst a) (g.inst a) := by
  simp only [arr, inst, sub, sub_ren_succ]

theorem unfoldStage (b : Bool) (i : Nat) :
    Head (stage b i) (if b then split (stage b (i+1)) else same (stage b (i+1))) := by
  refine ((left i delta (H b i)).left (step (C i))).trans ?_
  refine (right b i omega (plus (H b i)) (step (C i))).trans ?_
  change Head (app (operator b) (stage b (i+1))) _
  cases b <;> refine .cons .root ?_
  · change Head ((same (var 0)).inst _) _
    simp only [same, pow, arrow]
    exact .nil
  · change Head ((split (var 0)).inst _) _
    simp only [split, same, pow, arrow]
    exact .nil

def Stream (m : Term) := ∃ i ρ, m = (W i).ren ρ
def View (m : Term) := ∃ i ρ, m = (same (W i)).ren ρ

/-- All pairs alternate. The indices on the two sides need not agree. -/
theorem alternating : Alternates Stream View := by
  constructor
  · rintro _ ⟨i,ρ,rfl⟩
    have u : Head (W i) (split (W (i+1))) := unfoldStage true i
    refine ⟨_, _, _, u.ren ρ, i+1, fun j => under ρ (j+1), ?_⟩
    exact ren_ren _ _ _
  · rintro _ ⟨i,ρ,rfl⟩
    refine ⟨_, _, _, rfl, i, fun j => under ρ (j+1), ?_⟩
    exact ren_ren _ _ _

theorem different (i j : Nat) : ¬ Conv (W i) (same (W j)) :=
  apart alternating ⟨i,id,(Spines.renId _).symm⟩ ⟨j,id,(Spines.renId _).symm⟩

/-- Inverting formation shows that the families stay ordinarily sorted. -/
theorem sorted (b : Bool) (i : Nat) : D P [] (stage b i) s := by
  induction i with
  | zero => exact Subject.sound (seed b)
  | succ i ih =>
    have p := Subject.reduction ih (unfoldStage b i).red
    cases b
    · obtain ⟨_, g⟩ := domain p
      obtain ⟨_, t⟩ := domain g
      exact t
    · obtain ⟨_, g⟩ := domain p
      obtain ⟨_, t⟩ := domain g
      exact t

theorem refuses (i : Nat) (X T : Term) :
    ¬ D P [W i] (app (var 0) (lam X (var 0))) T := by
  have u : Head (W i) (split (W (i+1))) := unfoldStage true i
  exact noIdentity alternating .var (.start (sorted true i)) (u.red.ren Nat.succ)
    ⟨i+1, _, ren_ren _ _ _⟩ ⟨i+1, _, ren_ren _ _ _⟩

/-- A tempting replacement of head evaluation by unrestricted reduction
    would make the criterion false. Both views are now convertible. -/
theorem deliberate (i : Nat) :
    Red (Z i) (pow (arr (Z (i+1)) (same (Z (i+2))))) ∧
    Conv (Z i) (same (Z (i+1))) := by
  have u : Head (Z i) (same (Z (i+1))) := unfoldStage false i
  have v : Head (Z (i+1)) (same (Z (i+2))) := unfoldStage false (i+1)
  exact ⟨u.red.trans (.pi (.pi .refl (v.red.ren _)) .refl), .red u.red⟩

private theorem renameSame (a : Term) (ρ : Nat → Nat) :
    (same a).ren ρ = same (a.ren ρ) := by
  change pi (pi (a.ren ρ) ((a.ren Nat.succ).ren (under ρ))) s =
    pi (pi (a.ren ρ) ((a.ren ρ).ren Nat.succ)) s
  rw [ren_ren, ren_ren]
  rfl

theorem accepts (i : Nat) :
    D P [Z i] (app (var 0) (lam ((Z (i+1)).ren Nat.succ) (var 0))) s := by
  have u : Head (Z i) (same (Z (i+1))) := unfoldStage false i
  have f := Has.start (sorted false i)
  have p := Has.wk (sorted false (i+1)) (sorted false i)
  let a := (Z (i+1)).ren Nat.succ
  have l : D P [Z i] (lam a (var 0)) (arr a a) :=
    .abs (.start p) (.prod (u := ()) p (.wk p p) trivial)
  have q := Subject.reduction (sorted false i) u.red
  have k := Has.wk q (sorted false i)
  have r := u.red.ren Nat.succ
  rw [renameSame] at k r
  exact .app (B := s) (.conv rfl f k (.red r)) l

/-- Both families have the full binary product pattern at every
    finite depth. A leaf at the chosen cutoff can be anything. -/
inductive Pattern : Nat → Term → Prop where
  | zero {m : Term} : Pattern 0 m
  | more {k : Nat} {m a b : Term} :
      Head m (pi (pi a b) s) → Pattern k a → Pattern k b → Pattern (k+1) m

private theorem Pattern.ren {k : Nat} (h : Pattern k m) (ρ : Nat → Nat) :
    Pattern k (m.ren ρ) := by
  induction h generalizing ρ with
  | zero => exact .zero
  | more t _ _ i j => exact .more (t.ren ρ) (i ρ) (j (under ρ))

theorem patterns (k i : Nat) :
    Pattern k (W i) ∧ Pattern k (same (W i)) ∧ Pattern k (Z i) := by
  induction k generalizing i with
  | zero => exact ⟨.zero,.zero,.zero⟩
  | succ k ih =>
    obtain ⟨l,r,u⟩ := ih (i+1)
    have a := (ih i).1
    have p : Head (W i) (split (W (i+1))) := unfoldStage true i
    have t : Head (Z i) (same (Z (i+1))) := unfoldStage false i
    exact ⟨.more p l (r.ren _), .more .nil a (a.ren _), .more t u (u.ren _)⟩

/-- Head evaluation on both sides without a visible product can
    continue forever even on the diagonal. -/
def diagonal (m n : Term) := ∃ i, m = Z i ∧ n = Z i

theorem bothMove :
    (∀ m n, diagonal m n → ∃ a b, Head m a ∧ Head n b ∧ Inside diagonal a b) ∧
    diagonal (Z 0) (Z 0) ∧ Conv (Z 0) (Z 0) := by
  refine ⟨?_, ⟨0,rfl,rfl⟩, .red .refl⟩
  rintro _ _ ⟨i,rfl,rfl⟩
  have h : Head (Z i) (same (Z (i+1))) := unfoldStage false i
  exact ⟨_, _, h, h, .left (.dom (.inl ⟨i+1,rfl,rfl⟩))⟩

/-- Here the second side is already a product. Replace Head by Red on
    the other side and even this version would reject convertible terms. -/
def offset (m n : Term) :=
  ∃ i ρ, m = (Z i).ren ρ ∧ n = (same (Z (i+1))).ren ρ

theorem reduceInside :
    (∀ m n, offset m n → ∃ a, Red m a ∧ Inside offset a n) ∧
    offset (Z 0) (same (Z 1)) ∧ Conv (Z 0) (same (Z 1)) := by
  refine ⟨?_, ⟨0,id,(Spines.renId _).symm,(Spines.renId _).symm⟩, (deliberate 0).2⟩
  rintro _ _ ⟨i,ρ,rfl,rfl⟩
  exact ⟨_, (deliberate i).1.ren ρ, .left (.cod (.inr ⟨i+1, fun j => under ρ (j+1),
    ren_ren _ _ _, ren_ren _ _ _⟩))⟩

end FrontierResearch.TwinTest
