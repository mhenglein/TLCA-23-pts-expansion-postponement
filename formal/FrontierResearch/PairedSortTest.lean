import FrontierResearch.PairedSort

namespace FrontierResearch.PairedSortTest
open Tm Regular SortPaths PairedSort

inductive Level
  | c | i | p | u | q
open Level

inductive Ax : Level → Level → Prop
  | ci : Ax c i
  | cp : Ax c p
  | pu : Ax p u

inductive Ru (extra : Bool) : Level → Level → Level → Prop
  | pp : Ru extra p p p
  | pu : Ru extra p u p
  | ii : Ru extra i i q
  | pi : extra = true → Ru extra p i q

def table (extra : Bool) : Spec Level := ⟨Ax, Ru extra⟩

private theorem noPath {s} : ¬ Path (table false) p i s := by
  intro h
  cases h with
  | left _ _ r | right _ _ r => cases r

private theorem apart : ¬ Joint (table false) u i := by
  intro h
  cases h with
  | ax a b => cases a; cases b
  | prod r => cases r

theorem excluded {s} : ¬ Path (table false) p q s := by
  intro h
  cases h with
  | left _ r t _ j k | right _ r t _ j k =>
    cases t with
    | pi e => cases e
    | ii =>
      cases r with
      | pp => exact noPath k
      | pu => exact apart j

/-- No matter which D-sorted representatives were supplied. -/
theorem uniform {Γ : List (Tm Level)} {m n}
    (v : Valid (table false) .only Γ) (d : D (table false) Γ m (sort p))
    (e : D (table false) Γ n (sort q)) (c : Conv m n) :
    Repaired (table false) Γ m q := repair v d e c (fun _ b => (excluded b).elim)

theorem included : Path (table true) p q p :=
  .left (by intro h; cases h) Ru.pp (Ru.pi rfl) (.diag p) (.ax Ax.cp Ax.ci) (.stop p)

def T : Tm Level := pi (sort c) (sort c)
def M : Tm Level := app (lam (sort c) T) (var 0)

/-- In both tables the original subject cannot have the requested sort.
    The contraction to T nevertheless recovers that sorting. -/
theorem exampleBoth (b : Bool) :
    R (table b) [sort c] M (sort p) ∧ ¬ D (table b) [sort c] M (sort q) ∧
    Red M T ∧ R (table b) [sort c] T (sort q) := by
  have a : R (table b) [] (sort c) (sort p) := .ax Ax.cp
  have ai : R (table b) [] (sort c) (sort i) := .ax Ax.ci
  have d := Has.wk a a
  have e := Has.wk d d
  have f : R (table b) [sort c] (lam (sort c) T) (pi (sort c) (sort p)) :=
    .abs (.prod e (.wk e e) Ru.pp) (.prod d (.wk (.wk (.ax Ax.pu) a) d) Ru.pu)
  refine ⟨.app (B := sort p) f (.start a),?_,.beta,.prod (.wk ai a) (.wk (.wk ai a) d) Ru.ii⟩
  intro h
  obtain ⟨_,_,_,g,_⟩ := active h
  cases g

end FrontierResearch.PairedSortTest
