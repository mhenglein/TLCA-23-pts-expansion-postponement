import FrontierResearch.PairWitness.Record

namespace FrontierResearch.PairWitness.Record
open Tm Regular HeadFrame TwinStream WeakHead Uniqueness
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e q r : S}
  {A B L m f T : Tm S}

private theorem varSort {i} (d : D P Γ (var i) T) : ∃ s, D P Γ T (sort s) := by
  generalize eq : var i = x at d
  induction d generalizing i with
  | start a => exact ⟨_, .wk a a⟩
  | @wk _ m _ _ _ _ a h _ =>
    cases m with
    | var =>
      obtain ⟨_, k⟩ := h rfl
      exact ⟨_, .wk k a⟩
    | _ => cases eq
  | conv _ _ a _ => exact ⟨_, a⟩
  | reduce bad => cases bad
  | _ => cases eq

private theorem lower (h : Ready (up A)) : Ready A := by
  obtain ⟨_, _, t⟩ := h
  have k := t.ren Nat.pred
  unfold up at k
  rw [Thin.lower] at k
  exact ⟨_, _, k⟩

/-- A visit uses exactly the first product. The function f can be arbitrary. -/
def Next (r : S) (X m : Tm S) := ∃ f, Head m (pi X (app f (lam (sort r) (var 1))))

variable (g : Gate P e q r)
include g

private theorem terminalProduct (noneIn : ∀ s, ¬ P.ax s q)
    (d : D P Γ T (sort q)) : ∃ X Y, T = pi X Y := by
  cases T with
  | sort =>
    cases view d with
    | ax h p => cases sortEq p; exact (noneIn _ h).elim
  | var =>
    obtain ⟨_, z⟩ := varSort d
    cases view z with | ax a _ => exact (g.terminal a).elim
  | pi => exact ⟨_, _, rfl⟩
  | lam => exact (SortPaths.noLambda d).elim
  | app => exact (notApp g d).elim

private theorem demanded (noneIn : ∀ s, ¬ P.ax s q)
    (d : D P (A :: Γ) (app f (lam L (var 1))) T) (h : ¬ Ready A) :
    ∃ t, t ≠ r ∧ D P (A :: Γ) L (sort t) := by
  cases view d with
  | app _ a _ =>
    cases view a with
    | abs b k _ =>
      cases view k with
      | prod x y w _ =>
        refine ⟨_, fun eq => h ?_, x⟩
        subst_vars
        cases g.force w
        obtain ⟨_, _, eq⟩ := terminalProduct g noneIn y
        cases eq
        cases view b with
        | varAt j c =>
          cases lookupEq j (.succ .zero)
          obtain ⟨_, l, m⟩ := c.join
          obtain ⟨_, _, rfl, _⟩ := m.pi_inv
          exact lower (lower (readyOf (standard l)))

theorem record (noneIn : ∀ s, ¬ P.ax s q) (d : D P Γ m T) : Safe P r Γ m := by
  induction m generalizing Γ T with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j =>
    cases view d with
    | app f a _ => exact .app (i f) (j a)
  | lam _ _ i j =>
    cases view d with
    | abs b w _ =>
      obtain ⟨_, x⟩ := domain w
      exact .lam x (i x) (j b)
  | pi A B i j =>
    cases view d with
    | prod x y _ _ =>
      by_cases h : Ready A
      · obtain ⟨_, _, p⟩ := h
        exact .live x (i x) (j y) p ((i x).head x p)
      · refine .idle x (i x) (j y) ?_
        rintro _ _ rfl
        exact demanded g noneIn y h

private theorem child (h : Safe P r Γ m) :
    ∀ {X f}, m = pi X (app f (lam (sort r) (var 1))) → Acc (Next r) X := by
  induction h with
  | idle _ _ _ k =>
    intro X f eq
    cases eq
    obtain ⟨_, ne, d⟩ := k rfl
    cases view d with
    | ax a c => exact (ne ((sortEq c).symm.trans (g.only a))).elim
  | live _ _ _ p _ _ _ ih =>
    intro X f eq
    cases eq
    constructor
    rintro y ⟨w, t⟩
    exact ih (same p t rfl rfl)
  | _ => intro X f eq; cases eq

theorem accessible (noneIn : ∀ s, ¬ P.ax s q) (d : D P Γ m T) : Acc (Next r) m := by
  constructor
  rintro X ⟨f, p⟩
  exact child g ((record g noneIn d).head d p) rfl

omit g in
/-- There is no infinite chain of literal terminal-sort demands in
    the two-sort extension, even starting from just ordinary typing. -/
theorem finite (z : P.ax e e) (w : P.rule e e e)
    (U : Nat → Tm (Larger S)) {Ξ X} (d : D (PairWitness.extend P e) Ξ (U 0) X) :
    ¬ (∀ i, Next testSort (U (i+1)) (U i)) := by
  intro chain
  have a := accessible (gate z w) (by rintro (_ | (_ | t)) h <;> cases h) d
  suffices ∀ m, Acc (Next testSort) m → ∀ i, U i ≠ m from this _ a 0 rfl
  intro m h
  induction h with
  | intro m _ ih =>
    rintro i rfl
    exact ih _ (chain i) (i+1) rfl

end FrontierResearch.PairWitness.Record
