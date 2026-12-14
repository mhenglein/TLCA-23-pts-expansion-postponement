import DomainSpine
import FrontierResearch.ExtraArgument.Fixed.Normal

namespace FrontierResearch.BelowDomain
open Tm Regular Uniqueness SortPaths DomainLists
open ExtraArgument.Fixed (NF)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m n f a A B C T U V W X Y : Tm S} {p q s t i j : S} {k : Nat}

/-- No alternative, even outside the reducts of C, can support
    this introduction. The body and domain have already succeeded. -/
structure Blocked (P : Spec S) (Γ : List (Tm S)) (A m B C : Tm S) (s i j t : S) : Prop where
  source : R P (A :: Γ) m B
  first : R P Γ (pi A B) (sort s)
  second : D P (A :: Γ) m C
  annotation : R P Γ A (sort i)
  goal : D P (A :: Γ) C (sort j)
  rule : P.rule i j t
  body : Repair.Infer P (A :: Γ) m C
  never : ∀ ⦃E r⦄, Conv E C → R P (A :: Γ) m E → R P Γ (pi A E) (sort r) → False

def Miss (P : Spec S) (Γ : List (Tm S)) (m : Tm S) :=
  ∃ T U, R P Γ m T ∧ D P Γ m U ∧ ¬ Repair.Infer P Γ m U

inductive Found (P : Spec S) : List (Tm S) → Tm S → Prop where
  | atLam {Δ : List (Tm S)} {A m B C : Tm S} {s i j t : S} :
      Blocked P Δ A m B C s i j t → Found P Δ (lam A m)
  | ann {Δ : List (Tm S)} {A b : Tm S} : Found P Δ A → Found P Δ (lam A b)
  | body {Δ : List (Tm S)} {A b : Tm S} : Found P (A :: Δ) b → Found P Δ (lam A b)
  | dom {Δ : List (Tm S)} {A B : Tm S} : Found P Δ A → Found P Δ (pi A B)
  | cod {Δ : List (Tm S)} {A B : Tm S} : Found P (A :: Δ) B → Found P Δ (pi A B)
  | fn {Δ : List (Tm S)} {f a : Tm S} : Found P Δ f → Found P Δ (app f a)

theorem change (x : R P Γ m T) (c : Conv T U) : Repair.Infer P Γ m U := by
  obtain ⟨_, l, r⟩ := c.join
  exact ⟨_, r, .reduce rfl x l⟩

theorem liftCall (x : R P Γ f (pi A B)) (r : R P Γ a A)
    (g : Repair.Infer P Γ f (pi X Y)) (c : Conv (Y.inst a) U) : Repair.Infer P Γ (app f a) U := by
  obtain ⟨_, k, z⟩ := g
  obtain ⟨_, _, rfl, _, l⟩ := k.pi_inv
  obtain ⟨_, _, d, w⟩ := commonDomain (Subject.sound x) (Subject.sound z)
  obtain ⟨_, _, e, h, _⟩ := d.pi_inv
  cases e
  exact change (.app (.reduce rfl z (.pi h .refl)) (.reduce rfl r w))
    ((Conv.red (l.sub (single a))).symm.trans c)

theorem locate (x : R P Γ m T) (y : D P Γ m U) (no : ¬ Repair.Infer P Γ m U) :
    Found P Γ m := by
  induction m generalizing Γ T U with
  | var =>
    cases view (Subject.sound x) with
    | varAt i v =>
      cases view y with
      | varAt j w =>
        cases lookupEq i j
        exact (no (change x (v.symm.trans w))).elim
  | sort =>
    cases view y with
    | ax a c => exact (no (change ((valid x).sorts a) c)).elim
  | pi A B i j =>
    obtain ⟨_, rfl⟩ := constantTerm x (.inr ⟨_, _, rfl⟩)
    obtain ⟨_, _, a, b, _⟩ := Pair.form x
    cases view y with
    | prod d e r c =>
      apply Classical.byContradiction
      intro n
      have l := Classical.byContradiction (fun h => n (.dom (i a d h)))
      have k := Classical.byContradiction (fun h => n (.cod (j b e h)))
      exact no (change (.prod (Repair.exactSort l) (Repair.exactSort k) r) c)
  | app _ _ i _ =>
    obtain ⟨_, _, f, a, _⟩ := Pair.appInv x
    cases view y with
    | app g _ e => exact .fn (i f g (fun h => no (liftCall f a h e)))
  | lam A m i j =>
    obtain ⟨_, _, _, d, w⟩ := Repair.generation x
    obtain ⟨_, a⟩ := domain w
    cases view y with
    | abs u v c =>
      cases view v with
      | prod g h r _ =>
        apply Classical.byContradiction
        intro n
        have l := Classical.byContradiction (fun b => n (.ann (i a g b)))
        have k := Classical.byContradiction (fun b => n (.body (j d u b)))
        apply n
        exact .atLam ⟨d, w, u, Repair.exactSort l, h, r, k, fun _ _ e z y =>
          no (change (.abs z y) ((piCod _ e).trans c))⟩

theorem Blocked.separate (h : Blocked P Γ A m B C s i j t) : ¬ Conv B C :=
  fun c => h.never c h.source h.first

theorem Blocked.miss (h : Blocked P Γ A m B C s i j t) : Miss P Γ (lam A m) := by
  refine ⟨_, _, .abs h.source h.first, .abs h.second (.prod (Subject.sound h.annotation)
    h.goal h.rule), ?_⟩
  rintro ⟨_, r, z⟩
  obtain ⟨_, _, l, x, w⟩ := Repair.generation z
  obtain ⟨_, _, rfl, _, c⟩ := r.pi_inv
  obtain ⟨_, _, e, _, d⟩ := l.pi_inv
  cases e
  exact h.never ((Conv.red d).trans (.symm (.red c))) x w

end FrontierResearch.BelowDomain
