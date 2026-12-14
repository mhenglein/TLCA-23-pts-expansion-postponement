import FrontierResearch.FreshAppliedMark

namespace FrontierResearch.FreshApplied
open Tm Regular
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q r s t : S}
  {A B X T U V W f g b c a d m z w : Tm S} {σ τ : Nat → Tm S} {i j k l : Nat}
  {G : Tm S → Prop}

open MarkedStop (mark)

inductive Trace (P : Spec S) (e : S) : List (Tm S) → Nat → Tm S → Tm S → Prop where
  | same {Γ i T : _} : Trace P e Γ i T T
  | change {Γ i T : _} : Conv T (family e i) → Trace P e Γ i T (family e i)
  | stop {Γ i T m b q : _} : Trim e (good P e Γ) T (m.inst b) →
      D P Γ (m.inst b) (sort q) → Red m (mark i) → D P Γ b (sort e) →
      Conv T (app (var i) b) → Trace P e Γ i T (app (var i) b)
  | cod {Γ i A B X p : _} : D P Γ A (sort p) → Trace P e (A :: Γ) (i+1) B X →
      Trace P e Γ i (pi A B) (pi A X)

theorem Trace.conv (h : Trace P e Γ i T U) : Conv T U := by
  induction h with
  | same => exact .red .refl
  | change c | stop _ _ _ _ c => exact c
  | cod _ _ j => exact Uniqueness.piCod _ j

theorem Trace.move (h : Trace P e Γ i T U) (d : MapTo P .ordinary Γ Δ σ) (g : σ i = var j) :
    Trace P e Δ j (T.sub σ) (U.sub σ) := by
  induction h generalizing Δ σ j with
  | same => exact .same
  | change c =>
    have t := convSub c σ
    rw [familySub g] at t ⊢
    exact .change t
  | stop p x r y c =>
    have q := p.sub (G := good P e Δ) (τ := σ) (σ := σ)
      (fun _ k => transport k d) (fun _ => .same _) (fun _ _ => rfl)
    have a := transport x d
    have k := r.sub (lift σ)
    have z := convSub c σ
    rw [sub_inst] at q a
    simp only [mark, sub, lift, g, ren] at k z ⊢
    exact .stop q a k (transport y d) z
  | cod x _ f =>
    have a := transport x d
    exact .cod a (f (extend d a) (j := j+1) (by rw [lift, g]; rfl))

theorem Trace.up (h : Trace P e Γ i T U) (x : R P Γ A (sort s)) :
    Trace P e (A :: Γ) (i+1) (sh T) (sh U) := by
  let σ := fun i => (var (i+1) : Tm S)
  have a := Subject.sound x
  have d : MapTo P .ordinary Γ (A :: Γ) σ := by
    refine ⟨(valid a).extend a, ?_⟩
    intro i X l
    unfold σ
    rw [← ren_as_sub]
    exact .wk ((valid a).vars l) a
  simp only [sh, ren_as_sub]
  exact h.move d rfl

theorem Trace.project (h : Trace P e Γ i T U) (r : Red T V) :
    ∃ W, Trace P e Γ i V W ∧ Red U W := by
  induction h generalizing V with
  | same => exact ⟨_, .same, r⟩
  | change c => exact ⟨_, .change ((Conv.red r).symm.trans c), .refl⟩
  | @stop _ i _ _ _ _ p x t d c =>
    obtain ⟨_, k, q⟩ := p.project (goodClosed _ _ _) r x
    obtain ⟨_, _, w, y, rfl⟩ := MarkedStop.project t k
    have b := Red.app (Red.refl (t := var i)) w
    exact ⟨_, .stop q (Subject.reduction x k) y (Subject.reduction d w)
      ((Conv.red r).symm.trans (c.trans (.red b))), b⟩
  | cod d _ f =>
    obtain ⟨_, _, rfl, l, t⟩ := r.pi_inv
    obtain ⟨_, g, b⟩ := f t
    have z := g.move (VisibleArgument.lowerMap d l) rfl
    rw [sub_id, sub_id] at z
    exact ⟨_, .cod (Subject.reduction d l) z, .pi l b⟩

theorem Trace.sort (h : Trace P e Γ i T U) (w : Fresh P e) (x : R P Γ T (sort p)) :
    R P Γ U (sort p) := by
  induction h generalizing p with
  | same => exact x
  | change c =>
    have r := (bare _ _).down c
    exact (bare _ _).restore (valid x) (Subject.reduction (Subject.sound x) r)
  | stop h d v k c => exact restore w x h d v k c
  | cod _ _ j =>
    obtain ⟨_, _, a, b, rule⟩ := Pair.form x
    exact .prod a (j b) rule

end FrontierResearch.FreshApplied
