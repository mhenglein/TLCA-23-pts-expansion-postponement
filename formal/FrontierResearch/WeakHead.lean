import FrontierResearch.Parallel

/-!
Weak-head evaluation to a product. The intermediate relation below ignores
annotations and product components. It only preserves what evaluation inspects.
See sources/README.md for the earlier standardization results.
-/
namespace FrontierResearch.WeakHead
open Tm
universe u
variable {S : Type u} {m n v w f a b A B : Tm S}

inductive Step : Tm S → Tm S → Prop
  | root {A b a : Tm S} : Step (app (lam A b) a) (b.inst a)
  | left {f g a : Tm S} : Step f g → Step (app f a) (app g a)

theorem Step.red (h : Step m n) : Red m n := by
  induction h with
  | root => exact .beta
  | left _ i => exact .app i .refl

private theorem Step.map (h : Step m n) (σ : Nat → Tm S) :
    Step (m.sub σ) (n.sub σ) := by
  induction h with
  | root => rw [sub_inst]; exact .root
  | left _ i => exact .left i

/-- A finite weak-head path ending immediately at a product. -/
inductive ToPi : Tm S → Prop
  | found {A B : Tm S} : ToPi (pi A B)
  | next {m n : Tm S} : Step m n → ToPi n → ToPi m

/-- We only need head behavior. A product can match any product,
    and the annotation of a lambda will be discarded. -/
private inductive Sim : Tm S → Tm S → Prop
  | var {i : Nat} : Sim (var i) (var i)
  | sort {p : S} : Sim (sort p) (sort p)
  | done {A B C D : Tm S} : Sim (pi A B) (pi C D)
  | fn {A X b c : Tm S} : Sim b c → Sim (lam A b) (lam X c)
  | arg {f g a b : Tm S} : Sim f g → Sim a b → Sim (app f a) (app g b)
  | head {x y z : Tm S} : Step x y → Sim y z → Sim x z

private theorem Sim.id (m : Tm S) : Sim m m := by
  induction m with
  | var => exact .var
  | sort => exact .sort
  | pi => exact .done
  | lam _ _ _ i => exact .fn i
  | app _ _ i j => exact .arg i j

private theorem Sim.ren (h : Sim m n) (ρ : Nat → Nat) :
    Sim (m.ren ρ) (n.ren ρ) := by
  induction h generalizing ρ with
  | var => exact .var
  | sort => exact .sort
  | done => exact .done
  | fn _ i => exact .fn (i _)
  | arg _ _ i j => exact .arg (i _) (j _)
  | head s _ i =>
    refine .head ?_ (i ρ)
    rw [ren_as_sub, ren_as_sub]
    exact s.map _

private theorem Sim.sub (h : Sim m n) {σ τ : Nat → Tm S}
    (d : ∀ i, Sim (σ i) (τ i)) : Sim (m.sub σ) (n.sub τ) := by
  induction h generalizing σ τ with
  | var => exact d _
  | sort => exact .sort
  | done => exact .done
  | fn _ i =>
    apply Sim.fn
    apply i
    intro j; cases j with
    | zero => exact .var
    | succ j => exact (d j).ren _
  | arg _ _ i j => exact .arg (i d) (j d)
  | head s _ i => exact .head (s.map σ) (i d)

private theorem Sim.call (h : Sim f (lam A b)) (k : Sim a v) :
    Sim (app f a) (b.inst v) := by
  generalize e : lam A b = u at h
  induction h with
  | @fn L X x y d =>
    cases e
    refine .head (.root (A := L)) (d.sub (σ := single a) (τ := single v) ?_)
    intro i; cases i with
    | zero => exact k
    | succ => exact .var
  | head t _ i => exact .head (.left t) (i e)
  | _ => cases e

private theorem Sim.after (h : Sim m n) (p : Par n w) : Sim m w := by
  induction h generalizing w with
  | var => cases p; exact .var
  | sort => cases p; exact .sort
  | done => cases p; exact .done
  | fn _ i => cases p with | lam _ b => exact .fn (i b)
  | arg _ _ i j =>
    cases p with
    | app r s => exact .arg (i r) (j s)
    | beta r s => exact (i (.lam (.id _) r)).call (j s)
  | head t _ i => exact .head t (i p)

theorem standard (r : Red m (pi A B)) : ToPi m := by
  have h : Sim m (pi A B) := r.preserve (Q := Sim m) (fun d t => d.after t) (.id _)
  clear r
  generalize e : pi A B = u at h
  induction h with
  | done => exact .found
  | head t _ i => exact .next t (i e)
  | _ => cases e

/-- Either the head contraction has already been performed, or one
    contraction still suffices to get below its original contractum. -/
def Residual (n v : Tm S) : Prop :=
  Red n v ∨ ∃ w, Step v w ∧ Red n w

private theorem cross (s : Step m n) (p : Par m v) : Residual n v := by
  induction s generalizing v with
  | root =>
    cases p with
    | beta r t => exact .inl (r.inst t).red
    | app l t =>
      cases l with
      | lam _ r => exact .inr ⟨_, .root, (r.inst t).red⟩
  | left k ih =>
    cases p with
    | app r t =>
      rcases ih r with d | ⟨_, j, d⟩
      · exact .inl (.app d t.red)
      · exact .inr ⟨_, .left j, .app d t.red⟩
    | beta => cases k

theorem project (s : Step m n) (r : Red m v) : Residual n v := by
  apply r.preserve (Q := Residual n) _ (.inr ⟨n, s, .refl⟩)
  rintro _ _ (d | ⟨_, j, d⟩) p
  · exact .inl (d.trans p.red)
  · rcases cross j p with t | ⟨_, k, t⟩
    · exact .inl (d.trans t)
    · exact .inr ⟨_, k, d.trans t⟩

/-- No assumption on reduction lengths after a repair. An arbitrary
    directed path can be inserted after each selected head contraction. -/
theorem finish {G : Tm S → Prop} (h : ToPi m)
    (recover : ∀ {u z}, G u → Step u z → ∃ y, Red z y ∧ G y)
    (r : Red m v) (g : G v) : ∃ X Y, Red v (pi X Y) ∧ G (pi X Y) := by
  induction h generalizing v with
  | found =>
    obtain ⟨_, _, rfl, _, _⟩ := r.pi_inv
    exact ⟨_, _, .refl, g⟩
  | next s _ i =>
    rcases project s r with t | ⟨_, j, t⟩
    · exact i t g
    · obtain ⟨_, k, d⟩ := recover g j
      obtain ⟨_, _, l, e⟩ := i (t.trans k) d
      exact ⟨_, _, j.red.trans (k.trans l), e⟩

end FrontierResearch.WeakHead

namespace FrontierResearch.WeakHead
open Tm
universe u
variable {S : Type u} {m a A : Tm S} {i : Nat}

/-- Weak-head evaluation to a call of variable i, ignoring its argument. -/
inductive Sees (i : Nat) : Tm S → Prop
  | here {x : Tm S} : Sees i (app (Tm.var i) x)
  | next {m n : Tm S} : Step m n → Sees i n → Sees i m

/-- Expose one lambda, then inspect its body under the new binder. -/
inductive Under (i : Nat) : Tm S → Prop
  | found {X b : Tm S} : Sees (i+1) b → Under i (lam X b)
  | next {m n : Tm S} : Step m n → Under i n → Under i m

private theorem Sim.headVar (h : Sim m (Tm.var i)) (x : Tm S) : Sees i (app m x) := by
  generalize e : Tm.var i = v at h
  induction h with
  | var => cases e; exact .here
  | head s _ j => exact .next (.left s) (j e)
  | _ => cases e

private theorem Sim.callVar (h : Sim m (app (Tm.var i) a)) : Sees i m := by
  generalize e : app (Tm.var i) a = v at h
  induction h with
  | arg f _ => cases e; exact f.headVar _
  | head s _ j => exact .next s (j e)
  | _ => cases e

theorem observes (r : Red m (lam A (app (var (i+1)) a))) : Under i m := by
  have h : Sim m (lam A (app (var (i+1)) a)) :=
    r.preserve (Q := Sim m) (fun d t => d.after t) (.id _)
  clear r
  generalize e : lam A (app (var (i+1)) a) = v at h
  induction h with
  | fn b => cases e; exact .found b.callVar
  | head s _ j => exact .next s (j e)
  | _ => cases e

end FrontierResearch.WeakHead
