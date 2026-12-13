import FrontierResearch.Component
import FrontierResearch.SignedTest

namespace FrontierResearch.ComponentTest
open Tm Regular Component RigidList SortPaths RuleRoute

/-- a:o, and (a,o,o), (o,o,o). -/
def mixed : Spec Bool where
  ax p q := p = true ∧ q = false
  rule _ q r := q = false ∧ r = false

def a : Tm Bool := sort true
def o : Tm Bool := sort false
def call := app (lam a (var 0)) (var 0)

private theorem mixRule (p : Bool) : mixed.rule p false false := ⟨rfl,rfl⟩

theorem oneWay : Path mixed false false true ∧ Reach mixed false true ∧
    Active mixed true ∧ ¬ Reach mixed true false := by
  refine ⟨.dom .nil (mixRule false), ⟨_, .dom .nil (mixRule true)⟩,
    ⟨_, _, _, ⟨rfl, rfl⟩, mixRule false⟩, ?_⟩
  have all {p b} (h : Path mixed true p b) : p = true ∧ b = false := by
    induction h with
    | nil => exact ⟨rfl,rfl⟩
    | dom _ g i | cod _ g i => exact (Bool.false_ne_true (g.2.symm.trans i.1)).elim
  rintro ⟨_, w⟩
  exact Bool.false_ne_true (all w).1

private theorem starts {p q b} (w : Path mixed p q b) : (p = q ∧ b = false) ∨ p = false := by
  induction w with
  | nil => exact .inl ⟨rfl, rfl⟩
  | dom _ g i | cod _ g i => exact .inr (i.elim (fun e => e.1.trans g.2) id)

theorem mixedPasses : ¬ Obstruction mixed := by
  rintro ⟨t, w, h⟩
  have p : t = false := (starts w).elim (fun e => by cases e.2) id
  rcases h with ⟨_,_,_,z,_⟩ | ⟨_,_,_,z,_⟩ <;>
    exact Bool.false_ne_true (p.symm.trans z.1)

theorem mixedEP : EP mixed := postponement mixedPasses

/-- The application uses (o,o,o). Its occurrence as a domain in the
    next product uses (a,o,o). It has sort a and actually contracts. -/
theorem inside : R mixed [a] call a ∧ Red call (var 0) ∧ R mixed [a] (pi call a) o := by
  have d : R mixed [] a o := .ax ⟨rfl,rfl⟩
  have u : R mixed [a] a o := .wk d d
  have f : R mixed [a] (lam a (var 0)) (pi a a) :=
    .abs (.start u) (.prod u (.wk u u) (mixRule false))
  have g : R mixed [a] call a := .app (B := a) f (.start d)
  exact ⟨g, .beta, .prod g (.wk u g) (mixRule true)⟩

/-- With y:a and w:y, the variable w needs an expansion to get
    the requested type (λz:a.z) y. -/
theorem lastStep :
    D mixed [var 0, a] (var 0) (call.ren Nat.succ) ∧
    Final mixed [var 0, a] (var 0) (call.ren Nat.succ) ∧
    ¬ R mixed [var 0, a] (var 0) (call.ren Nat.succ) := by
  have y : R mixed [a] (var 0) a := .start (.ax ⟨rfl,rfl⟩)
  have k : D mixed [var 0, a] (var 0) (call.ren Nat.succ) :=
    .conv rfl (Subject.sound (.start y)) (Subject.sound (.wk inside.1 y))
      (.symm (.red (inside.2.1.ren _)))
  refine ⟨k, mixedEP _ _ _ k, ?_⟩
  intro h
  have r : Red (var 1) (call.ren Nat.succ) := Pair.varInv h .zero
  cases r.preserve (Q := fun z => z = var 1) (by rintro _ _ rfl q; cases q; rfl) rfl

/-- In simple types, an odd walk alone does not cause an obstruction. -/
theorem simplePasses : ¬ Obstruction SignedTest.simple := by
  rintro ⟨_, _, ⟨_, _, _, h, g⟩ | ⟨_, _, _, h, g, _⟩⟩
  · exact Bool.false_ne_true (g.2.1.symm.trans h.2)
  · exact Bool.false_ne_true (g.1.symm.trans h.2)

/-- System F. The second exception occurs without the first. -/
def poly : Spec Bool where
  ax p q := p = false ∧ q = true
  rule _ q r := q = false ∧ r = false

theorem polyBlocked : Obstruction poly ∧ (∀ t, ¬ Active poly t) := by
  have i : Together poly false false := ⟨Reach.refl _ _, Reach.refl _ _⟩
  have g : poly.rule false false false := ⟨rfl,rfl⟩
  refine ⟨⟨false, .dom .nil g, .inr ⟨true, false, false, ⟨rfl,rfl⟩, ⟨rfl,rfl⟩, i, i⟩⟩, ?_⟩
  rintro _ ⟨_,_,_,h,k⟩
  exact Bool.false_ne_true (k.1.symm.trans h.2)

/-- The typed substitution that breaks rigidity sends X to ΠY:★.Y. -/
theorem newProduct :
    R poly [] (pi o (var 0)) o ∧ MapTo poly .ordinary [o] [] (single (pi o (var 0))) ∧
    ¬ Rigid poly false [o] (single (pi o (var 0))) := by
  have u : R poly [] o a := .ax ⟨rfl,rfl⟩
  have k : R poly [] (pi o (var 0)) o := .prod u (.start u) ⟨rfl,rfl⟩
  refine ⟨k, Barrier.one (Subject.sound k), ?_⟩
  intro v
  obtain ⟨_, z⟩ := v (i := 0) (t := false) .zero (.red .refl) ⟨Reach.refl _ _, Reach.refl _ _⟩
  cases z

theorem diagonal : Obstruction Delay.P := by
  have h : Delay.P.rule () () () := trivial
  exact ⟨(), .dom .nil h, .inl ⟨(), (), (), trivial, h⟩⟩

end FrontierResearch.ComponentTest
