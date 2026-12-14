import FrontierResearch.LambdaInputCriterion
import FrontierResearch.SortPaths

namespace FrontierResearch.CloudPilot23
open Tm Regular Uniqueness SortPaths LambdaInput
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {p q : S} {m f a : Tm S}

-- Keep the domain index that Active forgets.
def AtDomain (P : Spec S) (p i : S) :=
  ∃ j k, P.ax p j ∧ P.rule i j k

def Twin (P : Spec S) (p q : S) :=
  Joint P p q ∧ ∃ i k, Joint P i k ∧ AtDomain P p i ∧ AtDomain P q k

theorem source (g : D P Γ (app f a) (sort p)) :
    ∃ A B i, D P Γ f (pi A B) ∧ D P Γ A (sort i) ∧ AtDomain P p i := by
  cases view g with
  | app h x e =>
    rcases regular h with ⟨_, bad⟩ | ⟨_, w⟩
    · cases bad
    cases view w with
    | prod d c r _ =>
      obtain ⟨_, l, k⟩ := e.join
      rw [k.fromSort] at l
      cases view (Subject.reduction (instantiate c x) l) with
      | ax b y =>
        cases sortEq y
        exact ⟨_, _, _, h, d, _, _, b, r⟩

theorem twin (g : D P Γ (app f a) (sort p)) (h : D P Γ (app f a) (sort q)) :
    Twin P p q := by
  obtain ⟨_, _, _, x, d, l⟩ := source g
  obtain ⟨_, _, _, y, e, r⟩ := source h
  obtain ⟨_, _, v, w⟩ := commonDomain x y
  have c := (Conv.red w).trans (piParts (.red v)).1.symm
  exact ⟨joint g h (.red .refl), _, _, joint d e c, l, r⟩

def Separated (P : Spec S) := ∀ {p q}, Twin P p q → p = q

theorem appUnique (h : Separated P) (g : D P Γ (app f a) (sort p))
    (d : D P Γ (app f a) (sort q)) : p = q := h (twin g d)

theorem ofFunctional (fn : Functional P) : Separated P := by
  intro p q t
  have j := t.1
  clear t
  induction j with
  | diag => rfl
  | ax a b => exact fn.ax a b
  | prod x y _ _ i j => cases i; cases j; exact fn.rule x y

-- On a potentially ambiguous call retain the original R input.
def Pick (P : Spec S) (p q s : S) :=
  s = p ∨ (s = q ∧ ¬ Twin P p q)

def Compatible (P : Spec S) :=
  ∀ {i j k l p q}, P.rule i j p → P.rule k l q → Joint P i k → Joint P j l →
    ∃ s t, Pick P i k s ∧ Pick P j l t ∧ P.rule s t q

theorem compatible (h : Separated P) : Compatible P := by
  have pick : ∀ x y, Pick P x y y := by
    intro x y
    by_cases w : Twin P x y
    · exact .inl (h w).symm
    · exact .inr ⟨rfl,w⟩
  intro i j k l p q _ r _ _
  exact ⟨_, _, pick i k, pick j l, r⟩

theorem recover (ok : Compatible P) (r : R P Γ m (sort p))
    (d : D P Γ m (sort q)) (nt : ∀ f a, m = app f a → ¬ Twin P p q) : R P Γ m (sort q) := by
  induction m generalizing Γ p q with
  | var =>
    cases view (Subject.sound r) with
    | varAt x c =>
      cases view d with
      | varAt y e =>
        cases lookupEq x y
        cases sortEq (c.symm.trans e)
        exact r
  | sort =>
    cases view d with
    | ax b e => cases sortEq e; exact (valid r).sorts b
  | lam => exact (noLambda d).elim
  | app => exact (nt _ _ rfl (twin (Subject.sound r) d)).elim
  | pi A B ih jh =>
    obtain ⟨_, _, x, y, u⟩ := Pair.form r
    cases view d with
    | prod a b v e =>
      cases sortEq e
      obtain ⟨_, _, l, k, w⟩ := ok u v (joint (Subject.sound x) a (.red .refl))
        (joint (Subject.sound y) b (.red .refl))
      apply Has.prod _ _ w
      · rcases l with rfl | ⟨rfl,n⟩
        · exact x
        · exact ih x a (fun _ _ _ => n)
      · rcases k with rfl | ⟨rfl,n⟩
        · exact y
        · exact jh y b (fun _ _ _ => n)

theorem product {A B : Tm S} (ok : Compatible P) (r : R P Γ (pi A B) (sort p))
    (d : D P Γ (pi A B) (sort q)) : R P Γ (pi A B) (sort q) :=
  recover ok r d (by intros; contradiction)

theorem noConflict (ok : Compatible P) (lo : Nat) : ¬ Conflict P lo := by
  rintro ⟨_, _, _, _, _, _, _, _, _, r, d, _, _, bad⟩
  exact bad .refl (product ok r d)

theorem remaining (ok : Compatible P) (lo : Nat) :
    ¬ EP P ↔ Gone P lo ∨ AtLambda P lo :=
  (criterion P lo).trans (or_iff_right (noConflict ok lo))

inductive Label | e | q | r
open Label

inductive Rule : Label → Label → Label → Prop
  | self : Rule e e e
  | other : Rule e e Label.q
  | change : Rule Label.q e Label.q
  | side : Rule r Label.q Label.q

def table : Spec Label := ⟨Eq, Rule⟩

theorem sideOnly {i k} (h : Joint table i k) : i = r ↔ k = r := by
  induction h with
  | diag => rfl
  | ax x y => change _ = _ at x y; cases x; cases y; rfl
  | prod x y _ _ _ _ => cases x <;> cases y <;> simp

theorem separated : Separated table := by
  rintro p s ⟨_, i, k, j, ⟨_, _, x, u⟩, _, _, y, v⟩
  have h := sideOnly j
  change _ = _ at x y
  cases x
  cases y
  cases u <;> cases v <;> simp_all

theorem exampleCase (lo : Nat) : ¬ Conflict table lo :=
  noConflict (compatible separated) lo

theorem witness :
    ¬ Functional table ∧ Active table e ∧ Active table Label.q ∧
    R table [] (pi (sort e) (sort e)) (sort e) ∧
    R table [] (pi (sort e) (sort e)) (sort Label.q) := by
  have z : R table [] (sort e) (sort e) := .ax rfl
  exact ⟨(fun fn => by cases fn.rule Rule.self Rule.other),
    ⟨_, _, _, rfl, Rule.self⟩, ⟨_, _, _, rfl, Rule.side⟩,
    .prod z (.wk z z) Rule.self, .prod z (.wk z z) Rule.other⟩

-- Even here a reduct may have an extra sort.
def T : Tm Label := pi (sort e) (sort e)
def call := app (lam (sort e) T) (sort e)

theorem boundary :
    R table [] call (sort e) ∧ Red call T ∧ R table [] T (sort Label.q) ∧
    ¬ D table [] call (sort Label.q) := by
  have z : R table [] (sort e) (sort e) := .ax rfl
  have w := witness.2.2.2
  have c : R table [] call (sort e) :=
    .app (B := sort e) (.abs (.wk w.1 z) w.1) z
  exact ⟨c, .beta, w.2, fun d => by cases appUnique separated (Subject.sound c) d⟩

def fork : Spec Bool := ⟨fun _ _ => True, fun i j _ => i = false ∧ j = false⟩

theorem strict : Compatible fork ∧ ¬ Separated fork := by
  refine ⟨fun u _ _ _ => ⟨_, _, .inl rfl, .inl rfl, u⟩, fun h => ?_⟩
  have a (p) : AtDomain fork p false := ⟨false, false, trivial, rfl, rfl⟩
  cases h ⟨.ax (a := false) trivial trivial, _, _, .diag _, a false, a true⟩

end FrontierResearch.CloudPilot23
