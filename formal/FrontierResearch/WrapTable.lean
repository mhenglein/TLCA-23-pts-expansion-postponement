import FrontierResearch.WrapSort
import FrontierResearch.Universal

namespace FrontierResearch.WrapTable
open Tm FiniteTable RuleRoute SortPaths Regular Interval Barrier WrapSort
universe u
variable {S : Type u} {P : Spec S} {s t : S} {b : Bool}

/-- Add o : q. An old result sort never acquires a new rule. -/
inductive More (S : Type u)
  | old : S → More S
  | o : More S
  | q : More S
open More

inductive Axiom (P : Spec S) : More S → More S → Prop
  | keep {s t : S} : P.ax s t → Axiom P (.old s) (.old t)
  | fresh : Axiom P .o .q

inductive Rule (P : Spec S) : More S → More S → More S → Prop
  | keep {s t r : S} : P.rule s t r → Rule P (.old s) (.old t) (.old r)
  | arg (s : S) : Rule P (.old s) .o .o
  | outer : Rule P .q .o .o

def add (P : Spec S) : Spec (More S) := ⟨Axiom P, Rule P⟩

variable {x y z : More S} {A : Table S}

theorem fromOld (h : Path (add P) (old s) x b) :
    ∃ t, x = old t ∧ Path P s t b := by
  induction h with
  | nil => exact ⟨_,rfl,.nil⟩
  | dom _ e i =>
    obtain ⟨_, rfl, j⟩ := i
    cases e with
    | keep r => exact ⟨_, rfl, .dom j r⟩
  | cod _ e i =>
    obtain ⟨_, rfl, j⟩ := i
    cases e with
    | keep r => exact ⟨_, rfl, .cod j r⟩

theorem toOld (h : Path P s t b) : Path (add P) (old s) (old t) b := by
  induction h with
  | nil => exact .nil
  | dom _ e i => exact .dom i (.keep e)
  | cod _ e i => exact .cod i (.keep e)

private theorem fromTop (h : Path (add P) q x b) : x = q ∧ b = false := by
  induction h with
  | nil => exact ⟨rfl,rfl⟩
  | dom _ e i | cod _ e i => cases i.1; cases e

theorem noReturn (h : Path (add P) o x b) (e : x = o) : b = false := by
  induction h with
  | nil => rfl
  | dom _ a _ => subst e; cases a
  | cod _ a i =>
    subst e
    cases a with
    | arg | outer => exact i rfl

private theorem activeOld (h : Active (add P) (old s)) : Active P s := by
  obtain ⟨_, _, _, a, r⟩ := h
  cases a with
  | keep d =>
    cases r with
    | keep z => exact ⟨_, _, _, d, z⟩

theorem quiet (h : Quiet P) : Quiet (add P) := by
  intro x a
  cases x with
  | o => cases noReturn a rfl
  | q => cases (fromTop a).2
  | old s =>
    obtain ⟨_, e, z⟩ := fromOld a
    cases e
    rintro _ ⟨_, w⟩ y
    obtain ⟨_, rfl, p⟩ := fromOld w
    exact h z ⟨_, p⟩ (activeOld y)

private theorem liftPath (e : In A P) (w : Path A.spec s t b) : Path P s t b := by
  induction w with
  | nil => exact .nil
  | dom _ r i => exact .dom i (e.2 r)
  | cod _ r i => exact .cod i (e.2 r)

theorem restrict (h : Quiet P) (e : In A P) : Quiet A.spec := by
  rintro _ k _ ⟨_, w⟩ ⟨_, _, _, a, r⟩
  exact h (liftPath e k) ⟨_, liftPath e w⟩ ⟨_, _, _, e.1 a, e.2 r⟩

/-- A gap in the enlarged system has a witness at an old sort.
    This does not compare argument classes across specifications. -/
private theorem source {I : Bounds (add P)} (k : Tight I) (bad : ¬ EP (add P)) :
    ∃ t, Live I (old t) := by
  have noneTop : ¬ Live I q := by
    apply LocalSign.excludeAt (fun z => by cases (fromTop z).2) _ k
    rintro _ ⟨_,e⟩ _
    cases (fromTop e).1
    exact Reach.refl _ _
  apply Classical.byContradiction
  intro n
  have noneBase : ¬ Live I o := by
    apply LocalSign.excludeAt (fun z => by cases noReturn z rfl) _ k
    intro x _ w
    cases x with
    | old t => exact (n ⟨t,w⟩).elim
    | q => exact (noneTop w).elim
    | o => exact Reach.refl _ _
  obtain ⟨x,w⟩ := nonempty bad I
  obtain ⟨s,y⟩ := (k.exactly.2 w.1).2.1
  have a : Live I s := ⟨x,w,_,.red .refl,y⟩
  cases s with
  | old t => exact n ⟨t,a⟩
  | o => exact noneBase a
  | q => exact noneTop a

/-- The original table is finite. The extension may have infinitely
    many rules even for a finite table on an infinite sort set. -/
theorem enlarged (h : Quiet A.spec) {I : Bounds (add A.spec)} (k : Tight I)
    (test : Check I o) : EP (add A.spec) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨s,z⟩ := source k bad
  obtain ⟨t,a,b⟩ := RuleRoute.choose A (live := fun p => Live I (old p)) z
  have min : Bottom (add A.spec) (Live I) (old t) := by
    rintro _ ⟨_,w⟩ g
    obtain ⟨_,rfl,e⟩ := fromOld w
    obtain ⟨_,u⟩ := b ⟨_,e⟩ g
    exact ⟨_,toOld u⟩
  have odd : Path (add A.spec) (old t) (old t) true :=
    Classical.byContradiction fun n => LocalSign.excludeAt n min k a
  refine exclude k test (q := q) Axiom.fresh Rule.outer ?_ odd (quiet h odd) a
  rintro _ ⟨_,w⟩
  obtain ⟨_,rfl,_⟩ := fromOld w
  exact .arg _

/-- Identify both fresh sorts only when translating a proof back.
    The extra diagonal rule in Guard.extendBy is never used for
    the argument class construction. -/
def merge : More S → Option S
  | .old s => some s
  | .o | .q => none

private theorem mergeAx (a : Axiom P x y) :
    (Guard.extendBy P (fun _ => False) (fun _ => True)).ax (merge x) (merge y) := by
  cases a with
  | keep h => exact h
  | fresh => trivial

private theorem mergeRule (a : Rule P x y z) :
    (Guard.extendBy P (fun _ => False) (fun _ => True)).rule (merge x) (merge y) (merge z) := by
  cases a with
  | keep h => exact h
  | arg | outer => trivial

private theorem roundTrip :
    Guard.changeSort merge ∘ Guard.changeSort (@old S) = Guard.up := by
  funext m
  change Guard.changeSort merge (Guard.changeSort old m) = Guard.changeSort some m
  induction m <;> simp only [Guard.changeSort, *, merge]

theorem preserve (e : EP (add P)) : EP P := by
  apply Universal.sufficient
  intro Γ T U p d red
  have a : R (add P) (Γ.map (Guard.changeSort old)) (Guard.changeSort old T) (sort (old p)) :=
    translate (Q := add P) old (fun h => Axiom.keep h) (fun h => Rule.keep h) d
  obtain ⟨r, v⟩ := Universal.necessary e a (Guard.reduces old red)
  have b := translate merge (Q := Guard.extendBy P (fun _ => False) (fun _ => True))
    (fun h => mergeAx h) (fun h => mergeRule h) v
  have w := congrFun (roundTrip (S := S)) U
  change Guard.changeSort merge (Guard.changeSort old U) = Guard.up U at w
  rw [List.map_map, roundTrip, w] at b
  have clean : Guard.Old (Γ.map Guard.up) := by
    intro y h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact Guard.cleanUp _
  obtain ⟨_,y⟩ := Guard.reflectExtension p b clean (Guard.cleanUp U)
  have r1 : Guard.back p ∘ Guard.up = id := funext (Guard.backUp p)
  rw [List.map_map, r1, List.map_id, Guard.backUp] at y
  exact ⟨(merge r).getD p, y⟩

/-- Exact equivalent of Q034, with one fixed extra sort pair and just
    one kind of term. See InertModel.argumentTest for the positive result. -/
theorem criterion :
    (∀ (S : Type u) (P : Spec S), Quiet P → EP P) ↔
    (∀ (S : Type u) (A : Table S), Quiet A.spec →
      ∃ I : Bounds (add A.spec), Tight I ∧ Check I o) := by
  constructor
  · intro all S A h
    obtain ⟨I,k⟩ := tight (add A.spec)
    exact ⟨I,k,necessary k (all _ _ (quiet h))⟩
  · intro all S P h
    apply Universal.sufficient
    intro Γ T U p d r
    obtain ⟨A,e,a⟩ := support d
    have j := restrict h e
    obtain ⟨I,k,t⟩ := all _ A j
    obtain ⟨q,y⟩ := Universal.necessary (preserve (enlarged j k t)) a r
    exact ⟨q,SignedRules.enlarge e y⟩

end FrontierResearch.WrapTable
