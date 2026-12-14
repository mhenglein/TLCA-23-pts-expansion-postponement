import IHeadExact

namespace FrontierResearch.IdentityHead
open Tm Regular Root Uniqueness
open Spines (Spine feed renId changeH)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
open ClosedWorld (K World Lower Upper)
open TwinStream (Head)
open WeakHead (Step)
universe u
variable {S : Type u} {P : Spec S} {e s : S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {σ : Nat → Tm S} {j : Nat}
  {X Y A B T U f d k i m n b a : Tm S} {xs : List (Tm S)}

variable {v w : Tm S}

def Stop (m : Tm S) := ∀ ⦃n⦄, Step m n → False

def Settles (m : Tm S) := ∃ n, Red m n ∧ Stop n

def NotFn (m : Tm S) := ∀ A b, m ≠ lam A b

theorem stepSub (h : Step m n) (σ : Nat → Tm S) : Step (m.sub σ) (n.sub σ) := by
  induction h with
  | root => rw [sub_inst]; exact .root
  | left _ i => exact .left i

theorem Stop.left (s : Stop (app f a)) : Stop f :=
  fun _ h => s (.left h)

theorem Stop.non (s : Stop (app f a)) : NotFn f := by
  rintro A b rfl
  exact s .root

theorem Stop.apply (s : Stop f) (z : NotFn f) (a : Tm S) : Stop (app f a) := by
  intro n h
  cases h with
  | root => exact z _ _ rfl
  | left t => exact s t

/- The local simulation below follows FrontierResearch.WeakHead,
   whose private simulation exports standardization for products.
   We need the conclusion at every weak-head stopping point. -/
/-- We only need head behavior. A product can match any product,
    and the annotation of a lambda will be discarded. -/
private inductive Trace : Tm S → Tm S → Prop
  | var {i : Nat} : Trace (var i) (var i)
  | sort {p : S} : Trace (sort p) (sort p)
  | done {A B C D : Tm S} : Trace (pi A B) (pi C D)
  | fn {A X b c : Tm S} : Trace b c → Trace (lam A b) (lam X c)
  | arg {f g a b : Tm S} : Trace f g → Trace a b → Trace (app f a) (app g b)
  | head {x y z : Tm S} : Step x y → Trace y z → Trace x z

private theorem Trace.id (m : Tm S) : Trace m m := by
  induction m with
  | var => exact .var
  | sort => exact .sort
  | pi => exact .done
  | lam _ _ _ i => exact .fn i
  | app _ _ i j => exact .arg i j

private theorem Trace.ren (h : Trace m n) (ρ : Nat → Nat) :
    Trace (m.ren ρ) (n.ren ρ) := by
  induction h generalizing ρ with
  | var => exact .var
  | sort => exact .sort
  | done => exact .done
  | fn _ i => exact .fn (i _)
  | arg _ _ i j => exact .arg (i _) (j _)
  | head s _ i =>
    refine .head ?_ (i ρ)
    rw [ren_as_sub, ren_as_sub]
    exact stepSub s _

private theorem Trace.sub (h : Trace m n) {σ τ : Nat → Tm S}
    (d : ∀ i, Trace (σ i) (τ i)) : Trace (m.sub σ) (n.sub τ) := by
  induction h generalizing σ τ with
  | var => exact d _
  | sort => exact .sort
  | done => exact .done
  | fn _ i =>
    apply Trace.fn
    apply i
    intro j; cases j with
    | zero => exact .var
    | succ j => exact (d j).ren _
  | arg _ _ i j => exact .arg (i d) (j d)
  | head s _ i => exact .head (stepSub s σ) (i d)

private theorem Trace.call (h : Trace f (lam A b)) (k : Trace a v) :
    Trace (app f a) (b.inst v) := by
  generalize e : lam A b = u at h
  induction h with
  | @fn L X x y d =>
    cases e
    refine .head (.root (A := L)) (d.sub (σ := Tm.single a) (τ := Tm.single v) ?_)
    intro i; cases i with
    | zero => exact k
    | succ => exact .var
  | head t _ i => exact .head (.left t) (i e)
  | _ => cases e

private theorem Trace.after (h : Trace m n) (p : Par n w) : Trace m w := by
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

private theorem Trace.finish (h : Trace m n) (z : Stop n) :
    ∃ u, Head m u ∧ Stop u ∧ (NotFn n → NotFn u) := by
  induction h with
  | var | sort | done =>
    exact ⟨_, .nil, (fun _ t => by cases t), fun _ _ _ t => by cases t⟩
  | fn =>
    exact ⟨_, .nil, (fun _ t => by cases t), fun h => (h _ _ rfl).elim⟩
  | arg _ _ j _ =>
    obtain ⟨_, d, q, y⟩ := j z.left
    exact ⟨_, d.left _, q.apply (y z.non) _, fun _ _ _ t => by cases t⟩
  | head s _ i =>
    obtain ⟨_, d, q, y⟩ := i z
    exact ⟨_, .cons s d, q, y⟩

theorem standard (s : Settles m) : ∃ n, Head m n ∧ Stop n := by
  obtain ⟨n, p, z⟩ := s
  have h : Trace m n := p.preserve (Q := Trace m) (fun d t => d.after t) (.id _)
  obtain ⟨_, d, q, _⟩ := h.finish z
  exact ⟨_, d, q⟩

theorem Settles.left (s : Settles (app f a)) : Settles f := by
  obtain ⟨n, p, z⟩ := s
  obtain ⟨_, _, q, _, rfl | ⟨_, _, rfl, _⟩⟩ := fromApp p
  · exact ⟨_, q, z.left⟩
  · exact ⟨_, q, fun _ h => by cases h⟩

theorem Settles.prefix (s : Settles (feed f xs)) : Settles f := by
  induction xs generalizing f with
  | nil => exact s
  | cons _ _ ih => exact (ih s).left

theorem reflect (h : Settles (m.sub σ)) : Settles m := by
  obtain ⟨_, p, z⟩ := standard h
  rcases PredicateHead.openHead p with ⟨_, q, rfl⟩ | ⟨j, xs, _, q⟩
  · exact ⟨_, q.red, fun _ k => z (stepSub k σ)⟩
  · have aux (f : Tm S) (v : Stop f) (k : NotFn f) (ys : List (Tm S)) :
        Stop (feed f ys) := by
      induction ys generalizing f with
      | nil => exact v
      | cons _ _ ih => exact ih _ (v.apply k _) (fun _ _ h => by cases h)
    exact ⟨_, q.red, aux (var j) (fun _ k => by cases k) (fun _ _ k => by cases k) xs⟩

end FrontierResearch.IdentityHead
