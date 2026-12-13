import FrontierResearch.ChangeDomain

namespace FrontierResearch.SortWitness
open Tm Regular Uniqueness
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {m n T U A B X Y a : Tm S} {s t : S}

def NoPi (m : Tm S) : Prop := ∀ {A B}, Red m (pi A B) → False
def NoSort (m : Tm S) : Prop := ∀ {s}, Red m (sort s) → False

/-- Record the subject as well as its two possible types. Any
    disagreement comes from a sort or product, possibly under lambdas. -/
private inductive Why : Tm S → Tm S → Tm S → Prop
  | equal {m T U : Tm S} : Conv T U → Why m T U
  | ax {m T U : Tm S} {p q r : S} : Red m (sort r) → Conv (sort p) T → Conv (sort q) U → Why m T U
  | prod {m T U A B : Tm S} {p q : S} : Red m (pi A B) → Conv (sort p) T → Conv (sort q) U → Why m T U
  | more {m T U A b B C : Tm S} : Red m (lam A b) → Why b B C →
      Conv (pi A B) T → Conv (pi A C) U → Why m T U

private theorem Why.pull (h : Why n T U) (r : Red m n) (l : Conv T A) (k : Conv U B) :
    Why m A B := by
  cases h with
  | equal e => exact .equal (l.symm.trans (e.trans k))
  | ax d x y => exact .ax (r.trans d) (x.trans l) (y.trans k)
  | prod d x y => exact .prod (r.trans d) (x.trans l) (y.trans k)
  | more d i x y => exact .more (r.trans d) i (x.trans l) (y.trans k)

private theorem Why.sub (h : Why m T U) (σ : Nat → Tm S) :
    Why (m.sub σ) (T.sub σ) (U.sub σ) := by
  induction h generalizing σ with
  | equal e => exact .equal (convSub e σ)
  | ax r x y => exact .ax (r.sub σ) (convSub x σ) (convSub y σ)
  | prod r x y => exact .prod (r.sub σ) (convSub x σ) (convSub y σ)
  | more r _ x y i => exact .more (r.sub σ) (i (lift σ)) (convSub x σ) (convSub y σ)

private theorem separate (c : Conv (sort s) (pi A B)) : False := by
  obtain ⟨_, l, r⟩ := c.join
  obtain ⟨_, _, rfl, _⟩ := r.pi_inv
  cases l.fromSort

private theorem Why.apply (h : Why m (pi A B) (pi X Y)) (a : Tm S) :
    Why (app m a) (B.inst a) (Y.inst a) := by
  cases h with
  | equal e => exact .equal (convSub (piParts e).2 (single a))
  | ax _ x _ | prod _ x _ => exact False.elim (separate x)
  | more d i x y =>
    exact (i.sub (single a)).pull ((Red.app d .refl).trans .beta)
      (convSub (piParts x).2 _) (convSub (piParts y).2 _)

private theorem explain (g : D P Γ m T) (h : D P Γ m U) : Why m T U := by
  induction m generalizing Γ T U with
  | var =>
    cases view g with
    | varAt a x =>
      cases view h with
      | varAt b y =>
        cases lookupEq a b
        exact .equal (x.symm.trans y)
  | sort =>
    cases view g with
    | ax _ x =>
      cases view h with
      | ax _ y => exact .ax .refl x y
  | pi =>
    cases view g with
    | prod _ _ _ x =>
      cases view h with
      | prod _ _ _ y => exact .prod .refl x y
  | lam _ _ _ j =>
    cases view g with
    | abs d _ x =>
      cases view h with
      | abs e _ y => exact .more .refl (j d e) x y
  | app _ a i _ =>
    cases view g with
    | app d _ x =>
      cases view h with
      | app e _ y => exact ((i d e).apply a).pull .refl x y

theorem alternatives (g : D P Γ m (sort s)) (h : D P Γ m (sort t)) :
    s = t ∨ (∃ p, Red m (sort p)) ∨ ∃ A B, Red m (pi A B) := by
  cases explain g h with
  | equal c => exact .inl (sortEq c)
  | ax r _ _ => exact .inr (.inl ⟨_, r⟩)
  | prod r _ _ => exact .inr (.inr ⟨_, _, r⟩)
  | more _ _ x _ => exact False.elim (separate x.symm)

theorem same (p : NoPi m) (q : NoSort m) (g : D P Γ m (sort s))
    (h : D P Γ n (sort t)) (c : Conv m n) : s = t := by
  obtain ⟨_, r, v⟩ := c.join
  rcases alternatives (Subject.reduction g r) (Subject.reduction h v) with
    e | ⟨_, d⟩ | ⟨_, _, d⟩
  · exact e
  · exact False.elim (q (r.trans d))
  · exact False.elim (p (r.trans d))

theorem transferPi (p : NoPi m) (c : Conv m n) : NoPi n := by
  intro A B r
  obtain ⟨_, d, e⟩ := (c.trans (.red r)).join
  obtain ⟨_, _, rfl, _⟩ := e.pi_inv
  exact p d

theorem transferSort (q : NoSort m) (c : Conv m n) : NoSort n := by
  intro s r
  obtain ⟨_, d, e⟩ := (c.trans (.red r)).join
  cases e.fromSort
  exact q d

/-- The two excluded shapes now concern an assigned type, not the
    subject. No functionality of either relation in the PTS is needed. -/
theorem uniqueAt (p : NoPi T) (q : NoSort T)
    (g : D P Γ m T) (h : D P Γ m U) : Conv T U := by
  cases explain g h with
  | equal c => exact c
  | ax _ c _ | prod _ c _ => exact False.elim (transferSort q c.symm .refl)
  | more _ _ c _ => exact False.elim (transferPi p c.symm .refl)

end FrontierResearch.SortWitness
