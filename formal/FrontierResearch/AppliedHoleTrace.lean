import FrontierResearch.AppliedHoleMark

namespace FrontierResearch.AppliedHole
open Tm Regular
open ContextStep (sh)
open Loop (Term s)
open Delay (P)
variable {Γ Δ : List Term} {A B X T U V W f g b c a d m t r p q v : Term} {σ τ : Nat → Term}
  {i j k l : Nat} {G : Term → Prop}

variable {o : Term}

open MarkedStop (mark)

/-- A relation on assigned types at one fixed family. At a result,
    the trimmed term has a generic presentation with a surviving
    whole argument. The original residual need only be convertible. -/
inductive Trace : List Term → Nat → Term → Term → Term → Prop where
  | same {Γ i o T : _} : Trace Γ i o T T
  | change {Γ i o T : _} : Conv T (family i o) → Trace Γ i o T (family i o)
  | stop {Γ i o T m b : _} : Trim (good Γ) o T (m.inst b) →
      D P Γ (m.inst b) s → Red m (mark i) → Conv T (app (var i) b) →
      Trace Γ i o T (app (var i) b)
  | cod {Γ i o A B X : _} : D P Γ A s → Trace (A :: Γ) (i+1) (sh o) B X →
      Trace Γ i o (pi A B) (pi A X)

theorem Trace.conv (h : Trace Γ i o T U) : Conv T U := by
  induction h with
  | same => exact .red .refl
  | change c | stop _ _ _ c => exact c
  | cod _ _ j => exact Uniqueness.piCod _ j

theorem Trace.move (h : Trace Γ i o T U) (d : MapTo P .ordinary Γ Δ σ) (g : σ i = var j) :
    Trace Δ j (o.sub σ) (T.sub σ) (U.sub σ) := by
  induction h generalizing Δ σ j with
  | same => exact .same
  | change c =>
    have t := convSub c σ
    rw [familySub g] at t ⊢
    exact .change t
  | stop p x r c =>
    have q := p.sub (G := good Δ) (τ := σ) (σ := σ)
      (fun _ k => transport k d) (fun _ => .same _) (fun _ _ => rfl)
    have a := transport x d
    have y := r.sub (lift σ)
    have z := convSub c σ
    rw [sub_inst] at q a
    simp only [mark, sub, lift, g, ren] at y z ⊢
    exact .stop q a y z
  | cod x _ f =>
    have a := transport x d
    have b := f (extend d a) (j := j+1) (by rw [lift, g]; rfl)
    rw [sh, sub_ren_succ] at b
    exact .cod a b

theorem Trace.up (h : Trace Γ i o T U) (x : R P Γ A s) :
    Trace (A :: Γ) (i+1) (sh o) (sh T) (sh U) := by
  let σ := fun i => (var (i+1) : Term)
  have a := Subject.sound x
  have d : MapTo P .ordinary Γ (A :: Γ) σ := by
    refine ⟨(valid a).extend a, ?_⟩
    intro i X l
    unfold σ
    rw [← ren_as_sub]
    exact .wk ((valid a).vars l) a
  simp only [sh, ren_as_sub]
  exact h.move d rfl

theorem Trace.project (h : Trace Γ i o T U) (a : D P Γ o s) (r : Red T V) :
    ∃ W, Trace Γ i o V W ∧ Red U W := by
  induction h generalizing V with
  | same => exact ⟨_, .same, r⟩
  | change c => exact ⟨_, .change ((Conv.red r).symm.trans c), .refl⟩
  | @stop _ i _ _ _ _ p x t c =>
    obtain ⟨_, k, q⟩ := p.project (goodClosed _) a r x
    obtain ⟨_, _, w, y, rfl⟩ := MarkedStop.project t k
    have b := Red.app (Red.refl (t := var i)) w
    exact ⟨_, .stop q (Subject.reduction x k) y
      ((Conv.red r).symm.trans (c.trans (.red b))), b⟩
  | @cod Γ i o A B X d _ f =>
    obtain ⟨_, _, rfl, l, t⟩ := r.pi_inv
    obtain ⟨_, g, b⟩ := f (.wk a d) t
    have z := g.move (VisibleArgument.lowerMap d l) rfl
    rw [sub_id, sub_id, sub_id] at z
    exact ⟨_, .cod (Subject.reduction d l) z, .pi l b⟩

structure Ready (Γ : List Term) (i : Nat) (o : Term) : Prop where
  point : R P Γ o s
  terminal : SortWitness.NoPi o
  familySort : R P Γ (family i o) s

theorem Ready.up (w : Ready Γ i o) (x : R P Γ A s) : Ready (A :: Γ) (i+1) (sh o) := by
  refine ⟨.wk w.point x, DependentDomain.upNP w.terminal, ?_⟩
  have k := Has.wk w.familySort x
  rwa [familyRen] at k

theorem Trace.sort (h : Trace Γ i o T U) (v : Ready Γ i o) (x : R P Γ T s) :
    R P Γ U s := by
  induction h with
  | same => exact x
  | change => exact v.familySort
  | stop p d r _ =>
    obtain ⟨_, _, k⟩ := transfer v.terminal v.point x p d
    obtain ⟨_, y⟩ := ProductHead.someSort k d
    exact MarkedStop.restore (Uniqueness.functionalReforms Reflection.oneSort.1) r y
  | cod _ _ j =>
    obtain ⟨_, _, a, b, rule⟩ := Pair.form x
    exact .prod a (j (v.up a) b) rule

end FrontierResearch.AppliedHole
