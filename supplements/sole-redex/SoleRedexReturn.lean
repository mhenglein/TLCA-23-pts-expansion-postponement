import SoleRedexSorted

namespace FrontierResearch.SoleRedex.Sorted
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules Tel Supply prod dummy dummySort checkSorted closedRen)
open ContextStep (sh)
open ShortContext.Pack (bundle use)
open ClosedReturn (identity H)
open HeadCall (CanType)
open Fixed (finish initialDomain spine args scope checkBody code withId useId)
open SortArgument (five call)
open SingleChange (SomeSort)
universe u
variable {S : Type u} {P : Spec S} {e p : S} {Γ Z : List (Tm S)}
  {W T U B A G X Y m J E : Tm S} {σ : Nat → Tm S}

/-- The principal result after applying a variable to the supply
    also bounds all assignment choices at lambda introduction. -/
theorem principal (x : R P [] (prod Z E) (sort e))
    (k : R P Γ (probe Z E σ) T) :
    Red (pi (prod Z E) (sh (E.sub σ))) T := by
  obtain ⟨_, _, d, j, _⟩ := Repair.generation k
  have l : Lookup (prod Z E :: Γ) 0 (prod Z E) := by
    have a : Lookup (prod Z E :: Γ) 0 (sh (prod Z E)) := .zero
    rwa [sh, closedRen x] at a
  have b := NormalTelescope.principalClosed (σ := fun i => sh (σ i)) x l j
  rw [sh, ren_sub]
  exact .trans (.pi .refl b) d

theorem agree (r : Rules P e) (v : Fixed.Input P e B W)
    (x : R P [W] (lam (initialDomain e B) (spine e)) T)
    (y : R P [W] (lam (finish e B) (spine e)) U) : Conv U T := by
  have a := principal (Z := scope e B) (E := withId e B) (σ := args e) (v.idStart r) x
  have b := principal (Z := scope e B) (E := checkBody e B) (σ := args e) (v.step r).right y
  have f : Red (withId e B) (checkBody e B) :=
    .pi .refl (.app .refl ((Red.lam .refl ((Red.app .beta .refl).ren Nat.succ)).ren _))
  exact (Conv.red ((Red.pi (v.erase r).one.red ((f.sub (args e)).ren Nat.succ)).trans b)).symm.trans
    (.red a)

theorem tagReturn (r : Rules P e) (v : Fixed.Input P e B W)
    (h : CanType P [W] (five e)) : R P [W] ((checkBody e B).sub (args e)) (sort e) := by
  obtain ⟨_, U, _, k, a, u⟩ := ContextForce.sortedBody (m := call e) r.ax ⟨_, .refl, h⟩
  have n : NF (call e) := .app .var .sort (by intro _ _ eq; cases eq)
  cases n.frozen k
  have t : R P [] (B.inst (identity e)) (sort e) :=
    instantiate v.typed (ClosedReturn.fixed r).2.2.2
  have b := Has.wk t v.domain
  obtain ⟨_, l, j⟩ := v.agrees.join
  obtain ⟨_, _, rfl, p, d⟩ := j.pi_inv
  cases p.fromSort
  have w := SortArgument.applyAtSort r.toRules v.domain l
  have c := (Pair.agree a w).trans (Conv.red ((d.sub (Tm.single (sort e))).ren Nat.succ)).symm
  rw [← inst, inst_ren_succ] at c
  have m := Has.abs (Has.wk a ((valid u).sorts r.ax)) (dummySort r u)
  have z := checkSorted r b
  obtain ⟨_, i, o⟩ := c.join
  have q : Conv (dummy e U) (dummy e (sh (B.inst (identity e)))) :=
    (Conv.red (PairWitness.boxRed e i)).trans (.symm (.red (PairWitness.boxRed e o)))
  have y := NormalTelescope.applyConv (B := sort e) (.start z) (.wk m z)
    (Spines.convRen q Nat.succ)
  rw [checkBody, ActualIdentity.tagSub, sh, args, sub_ren_succ]
  exact .prod z y (r.rule _)

theorem restoreSort (r : Rules P e) (v : Fixed.Input P e B W)
    (x : R P [W] (lam (initialDomain e B) (spine e)) T) (t : R P [W] T (sort e))
    (h : CanType P [W] (five e)) : R P [decl e W T] (term e (finish e B)) (sort e) := by
  obtain ⟨_, k, _⟩ := write (Z := scope e B) (E := checkBody e B)
    r (v.step r).right (v.supply r) ⟨_, _, .refl, tagReturn r v h⟩
  exact acceptAt r v.domain t (v.step r).right k (agree r v x k)


theorem openResult (r : Rules P e) (w : R P [] W (sort e)) (p : TwinStream.Head W (pi A B))
    (x : Red A (sort e)) :
    CanType P [W] (five e) ↔ SomeSort P [] (B.inst (sort e)) := by
  constructor
  · intro h
    obtain ⟨_, _, _, k, a, b⟩ := ContextForce.sortedBody (m := call e) r.ax ⟨_, .refl, h⟩
    have n : NF (call e) := .app .var .sort (by intro _ _ eq; cases eq)
    cases n.frozen k
    obtain ⟨_, d, u⟩ := NormalTelescope.strip (valid w) (SortArgument.principal p a) b
    exact ⟨_, _, d, u⟩
  · rintro ⟨_, _, d, u⟩
    have a := SortArgument.applyAtSort r.toRules w (p.red.trans (.pi x .refl))
    have k := Has.reduce rfl a (d.ren Nat.succ)
    exact ⟨_, .abs (.wk k ((valid a).sorts r.ax)) (dummySort r (.wk u w))⟩

/-- Exact readback on each instance, including after a choice of
    a further reduced, sorted assignment T of the source lambda. -/
theorem pointwise (r : Rules P e) (v : Fixed.Input P e X W)
    (h : R P [W] (lam (initialDomain e X) (spine e)) T) (t : R P [W] T (sort e))
    (ex : Red W (dummy e J)) (p : TwinStream.Head W (pi A B)) :
    let g := decl e W T
    let y := term e (finish e X)
    (CanType P [g] y ↔ SomeSort P [] (B.inst (sort e))) ∧
    (SomeSort P [] (B.inst (sort e)) ↔ R P [g] y (sort e)) := by
  obtain ⟨_, _, eq, l, _⟩ := (p.factor ex).pi_inv
  cases eq
  have k := openResult r v.domain p l
  have a := fun (u : CanType P [decl e W T] (term e (finish e X))) =>
    k.mp (project r v ex u)
  have b := fun (u : SomeSort P [] (B.inst (sort e))) => restoreSort r v h t (k.mpr u)
  exact ⟨⟨a, fun u => ⟨_, b u⟩⟩, ⟨b, fun u => a ⟨_, u⟩⟩⟩

/-- A failure gives permanent loss at every specified J, even if
    the common return is strictly below the first product. -/
theorem missing (r : Rules P e) (v : Miss P e B W T)
    (ex : Red W (dummy e J)) : ¬ SomeSort P [] J := by
  rintro ⟨_, _, d, u⟩
  have a := SortArgument.applyAtSort r.toRules v.input.domain ex
  rw [inst_ren_succ] at a
  have k := Has.reduce rfl a (d.ren Nat.succ)
  exact v.lost ⟨_, restoreSort r v.input v.expanded v.assignment
    ⟨_, .abs (.wk k ((valid a).sorts r.ax)) (dummySort r (.wk u v.input.domain))⟩⟩

/-- A positive control in the fixed family. There is a genuine
    identity redex. Both sides have the requested sort. -/
theorem control (r : Rules P e) :
    ∃ Z E σ W J T, Fixed.Request P e Z E σ W J ∧
      let B := code e Z E σ
      let G := decl e W T
      let x := term e (initialDomain e B)
      let y := term e (finish e B)
      R P [] G (sort e) ∧ Erase x y ∧ NF y ∧ R P [G] x (sort e) ∧ R P [G] y (sort e) := by
  have a : R P [] (sort e) (sort e) := .ax r.ax
  have d : Supply P [] [] var := ⟨valid a, fun _ k => (Nat.not_lt_zero _ k).elim, fun l => by cases l⟩
  have j : Fixed.Request P e [] (sort e) var (dummy e (sort e)) (sort e) :=
    ⟨.nil, a, .sort, d, dummySort r a, .refl, .refl⟩
  have v := j.input r
  obtain ⟨T, k, t⟩ := v.idSource r
  have h := NormalTelescope.genericFive r a
  exact ⟨_, _, _, _, _, T, j, (wellFormed r v.domain t).2, erase r (v.erase r),
    normal r (v.step r).normal, acceptAt r v.domain t (v.idStart r) k (.red .refl),
    restoreSort r v k t ⟨_, h⟩⟩

end FrontierResearch.SoleRedex.Sorted
