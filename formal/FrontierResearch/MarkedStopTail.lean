import FrontierResearch.MarkedStopDomain

namespace FrontierResearch.MarkedStop
open Tm Regular BareResult Uniqueness
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {T U V W X Y A B L m a b f Z : Tm S} {s t e p q : S}
  {n k i : Nat} {C : Tm S} {σ : Nat → Tm S}

def family (C : Tm S) (i : Nat) := pi C (mark i)

theorem bare (h : Bare C) (i : Nat) : Bare (family C i) := .prod h (.app .var .var)

/-- The variable in the head is older than the n local binders.
    At a stop we remember a generic context Z with a surviving hole,
    as well as the actual instance. -/
inductive Tail (P : Spec S) : Nat → List (Tm S) → Tm S → Tm S → Prop
  | same {n Γ T : _} : Tail P n Γ T T
  | family {n Γ T i C : _} : n ≤ i → Ready P n C → Red T (MarkedStop.family C i) →
      Tail P n Γ T (MarkedStop.family C i)
  | stop {n Γ Z a i C : _} : n ≤ i → Ready P n C → Red Z (mark i) → D P Γ a C →
      Tail P n Γ (Z.inst a) (app (var i) a)
  | cod {n Γ A B E s : _} : D P Γ A (sort s) →
      Tail P (n+1) (A :: Γ) B E → Tail P n Γ (pi A B) (pi A E)

theorem Tail.red (h : Tail P n Γ T U) : Red T U := by
  induction h with
  | same => exact .refl
  | family _ _ r => exact r
  | stop _ _ r _ => exact r.sub (single _)
  | cod _ _ j => exact .pi .refl j

theorem Tail.move (h : Tail P n Γ T U) (g : MapTo P .ordinary Γ Δ σ) (w : Keeps n k σ) :
    Tail P k Δ (T.sub σ) (U.sub σ) := by
  induction h generalizing k Δ σ with
  | same => exact .same
  | @family n Γ T i C l b r =>
    obtain ⟨j,y,x⟩ := w i l
    have t := r.sub σ
    simp only [MarkedStop.family,mark,Tm.sub,lift,x,Tm.ren] at t ⊢
    exact .family y (b.move w) t
  | @stop n Γ Z a i C l b r d =>
    obtain ⟨j,y,x⟩ := w i l
    have t := r.sub (lift σ)
    rw [sub_inst]
    simp only [mark,Tm.sub,lift,x,Tm.ren] at t ⊢
    exact .stop y (b.move w) t (transport d g)
  | cod x _ j =>
    have d := transport x g
    exact .cod d (j (extend g d) w.lifted)

private theorem narrow (h : D P Γ A (sort s)) (r : Red A X) :
    MapTo P .ordinary (A :: Γ) (X :: Γ) var := by
  have d := Subject.reduction h r
  refine ⟨(valid d).extend d, ?_⟩
  intro i U l
  rw [sub_id]
  cases l with
  | zero => exact .conv rfl (.start d) (.wk h d) (.symm (.red (r.ren _)))
  | succ g => exact .wk ((valid d).vars g) d

theorem Tail.project (h : Tail P n Γ T U) (r : Red T V) :
    ∃ W, Tail P n Γ V W ∧ Red U W := by
  induction h generalizing V with
  | same => exact ⟨_, .same, r⟩
  | @family n Γ T i C l b h =>
    have p := (bare b.here.1 i).down ((Conv.red r).symm.trans (.red h))
    exact ⟨_,.family l b p,.refl⟩
  | @stop n Γ Z a i C l b t d =>
    obtain ⟨_,_,p,h,rfl⟩ := MarkedStop.project t r
    exact ⟨_,.stop l b h (Subject.reduction d p),.app .refl p⟩
  | @cod n Γ A B E s g _ i =>
    obtain ⟨_, _, rfl, l, t⟩ := r.pi_inv
    obtain ⟨_, a, b⟩ := i t
    have z := a.move (k := n+1) (narrow g l) (fun i l => ⟨i,l,rfl⟩)
    rw [sub_id, sub_id] at z
    exact ⟨_, .cod (Subject.reduction g l) z, .pi l b⟩

theorem Tail.up (h : Tail P n Γ T U) (d : R P Γ A (sort s)) :
    Tail P (n+1) (A :: Γ) (T.ren Nat.succ) (U.ren Nat.succ) := by
  let σ := fun i => (var (i+1) : Tm S)
  have a := Subject.sound d
  have e : MapTo P .ordinary Γ (A :: Γ) σ := by
    refine ⟨(valid a).extend a, ?_⟩
    intro i X l
    unfold σ
    rw [← ren_as_sub]
    exact .wk ((valid a).vars l) a
  rw [ren_as_sub, ren_as_sub]
  exact h.move e (fun i l => ⟨i+1,Nat.succ_le_succ l,rfl⟩)

theorem Tail.sort (h : Tail P n Γ T U)
    (w : R P Γ T (Tm.sort q)) : R P Γ U (Tm.sort q) := by
  induction h generalizing q with
  | same => exact w
  | family _ b r => exact (bare b.here.1 _).restore (valid w) (Subject.reduction (Subject.sound w) r)
  | stop _ b r d => exact atStop b d r w
  | cod _ _ j =>
    obtain ⟨_,_,x,y,u⟩ := Pair.form w
    exact .prod x (j y) u

end FrontierResearch.MarkedStop
