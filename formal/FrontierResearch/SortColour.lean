import FrontierResearch.Pivotal
import FrontierResearch.Uniqueness

namespace FrontierResearch.SortColour
open Tm Regular Spines Alternating Pivotal Uniqueness
universe u

/-- Sort names can differ. Only their colours must agree at an axiom
    and a product must have the codomain colour, opposite its domain. -/
structure Rules {S : Type u} (P : Spec S) (c : S → Bool) : Prop where
  ax : ∀ {s t u}, P.ax s t → P.ax s u → c t = c u
  rule : ∀ {s t u}, P.rule s t u → c s ≠ c u ∧ c t = c u

variable {S : Type u} {P : Spec S} {c : S → Bool} {Γ : List (Tm S)}
  {A B T U X Y m n : Tm S} {s t : S}

/-- Two possible ordinary assignments, compared through any leading products. -/
private inductive Agree (c : S → Bool) : Tm S → Tm S → Prop where
  | same {T U : Tm S} : Conv T U → Agree c T U
  | last {T U : Tm S} {s t : S} : c s = c t →
      Conv (sort s) T → Conv (sort t) U → Agree c T U
  | more {A B C T U : Tm S} : Agree c B C →
      Conv (pi A B) T → Conv (pi A C) U → Agree c T U

private theorem Agree.move (g : Agree c T U) (l : Conv T X) (r : Conv U Y) :
    Agree c X Y := by
  cases g with
  | same k => exact .same (l.symm.trans (k.trans r))
  | last e a b => exact .last e (a.trans l) (b.trans r)
  | more p a b => exact .more p (a.trans l) (b.trans r)

private theorem Agree.sub (g : Agree c T U) (σ : Nat → Tm S) :
    Agree c (T.sub σ) (U.sub σ) := by
  induction g generalizing σ with
  | same k => exact .same (convSub k _)
  | last e a b => exact .last e (convSub a _) (convSub b _)
  | @more A _ _ _ _ _ a b i =>
    exact .more (A := A.sub σ) (i (lift σ)) (convSub a σ) (convSub b σ)

private theorem apart (q : Conv (sort s) (pi A B)) : False := by
  obtain ⟨_, a, b⟩ := q.join
  obtain ⟨_, _, rfl, _⟩ := b.pi_inv
  cases a.fromSort

private theorem Agree.call (g : Agree c (pi A B) (pi X Y)) (a : Tm S) :
    Agree c (B.inst a) (Y.inst a) := by
  cases g with
  | same k => exact .same (convSub (piParts k).2 (single a))
  | last _ l _ => exact (apart l).elim
  | more p l r => exact (p.move (piParts l).2 (piParts r).2).sub (single a)

private theorem Agree.colour (g : Agree c (sort s) (sort t)) : c s = c t := by
  cases g with
  | same k => exact congrArg c (sortEq k)
  | last e a b => cases sortEq a; cases sortEq b; exact e
  | more _ a _ => exact (apart a.symm).elim

private theorem agree (r : Rules P c) (g : D P Γ m T) (h : D P Γ m U) : Agree c T U := by
  induction m generalizing Γ T U with
  | var =>
    cases view g with
    | varAt a x =>
      cases view h with
      | varAt b y =>
        cases lookupEq a b
        exact .same (x.symm.trans y)
  | sort =>
    cases view g with
    | ax a x =>
      cases view h with
      | ax b y => exact .last (r.ax a b) x y
  | pi _ _ _ j =>
    cases view g with
    | prod _ b p x =>
      cases view h with
      | prod _ d q y =>
        exact .last ((r.rule p).2.symm.trans ((j b d).colour.trans (r.rule q).2)) x y
  | lam _ _ _ j =>
    cases view g with
    | abs b _ x =>
      cases view h with
      | abs d _ y => exact .more (j b d) x y
  | app _ a i _ =>
    cases view g with
    | app b _ x =>
      cases view h with
      | app d _ y => exact ((i b d).call a).move x y

theorem uniqueColour (r : Rules P c) (g : D P Γ m (sort s)) (h : D P Γ n (sort t))
    (q : Conv m n) : c s = c t := by
  obtain ⟨_, l, k⟩ := q.join
  exact (agree r (Subject.reduction g l) (Subject.reduction h k)).colour

/-- Define a total colouring. Only the value on sorted types matters. -/
noncomputable def paint (P : Spec S) (c : S → Bool) (x : Node S) : Bool := by
  classical
  exact decide (∃ t, D P x.ctx x.type (sort t) ∧ c t = true)

theorem value (r : Rules P c) {x : Node S} (k : D P x.ctx x.type (sort s)) :
    paint P c x = c s := by
  classical
  unfold paint
  cases e : c s with
  | true => exact decide_eq_true ⟨s, k, e⟩
  | false =>
    apply decide_eq_false
    rintro ⟨t, d, p⟩
    exact Bool.false_ne_true (e.symm.trans ((agree r k d).colour.trans p))

/-- Adding an argument of the starting colour cannot change any list.
    The codomain retains that colour after each actual substitution. -/
theorem omitSame (r : Rules P c) {M : Pool S} {y : Node S} {args : List (Tm S)}
    (k : D P Γ T (sort s)) (e : paint P c y = c s)
    (path : Spine P (usePool (add M y)) Γ T args U) :
    Spine P (usePool M) Γ T args U := by
  induction path generalizing s with
  | nil q => exact .nil q
  | cons q d g a _ ih =>
    cases view d with
    | prod u v triple convert =>
      cases sortEq convert
      have eq := e.trans (uniqueColour r k d q)
      refine .cons q d g ?_ (ih (instantiate v g) (eq.trans (r.rule triple).2.symm))
      rcases a with z | z
      · exact z
      · subst y
        exact ((r.rule triple).1 ((value r u).symm.trans eq)).elim

theorem colours (r : Rules P c) : Colours P (paint P c) := by
  rintro x y ⟨M, _, _, _, g, no⟩ e
  apply no
  refine ⟨g.1, g.2.1, ?_⟩
  obtain ⟨s, k⟩ := g.2.1
  intro Δ ρ w args U path V p
  exact g.2.2 w (omitSame r (s := s) (w.ordinary k) (e.symm.trans (value r k)) path) p

theorem postponement (r : Rules P c) : EP P := coloured (colours r)

end FrontierResearch.SortColour
