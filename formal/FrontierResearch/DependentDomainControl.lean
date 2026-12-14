import FrontierResearch.DependentDomainInfinite

namespace FrontierResearch.DependentDomain.Control
open Tm Regular
open Loop (Term s pow U sigma diag delta plus step call)
open DemandTest (C)
open Delay (P)
open HeadCall (CanType)
open NormalReturn (arr)
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open PairWitness.Stages (combine precompose)
variable {X Y T f a : Term}

open SupplyReturn (Right)

def K := arr s s
def ident := lam s (var 0)
def common := arr s (tower 1)
def delay (A a : Term) := app (lam A (sh common)) a
def old := delay K ident
def fresh := delay s s
def use (X : Term) := pi K (app (var 0) (sh X))

theorem sortStar : R P [] s s := .ax trivial
theorem kind : R P [] K s := .prod sortStar (.wk sortStar sortStar) trivial
theorem idTyped : R P [] ident K := .abs (.start sortStar) kind

theorem delayRed (A a : Term) : Red (delay A a) common := by
  have h := Red.beta (A := A) (a := a) (b := sh common)
  rwa [inst_ren_succ] at h

theorem delayTyped {A : Term} (x : R P [] A s) (y : R P [] a A) : R P [] (delay A a) s := by
  have h : R P [] common s := .prod sortStar (.wk (sorted 1) sortStar) trivial
  exact .app (B := s) (.abs (s := ()) (.wk h x) (.prod x (.wk sortStar x) trivial)) y

theorem useTyped (x : R P [] X s) : R P [] (use X) s :=
  .prod kind (.app (B := s) (.start kind) (.wk x kind)) trivial

theorem availableFresh : endpoints P [] fresh :=
  add (.typ (.functional Reflection.oneSort.1) (.inr ⟨_, _, delayRed s s, endpoint 1⟩)
    (delayTyped sortStar sortStar))

theorem changed : Patch (endpoints P []) (use old) (use fresh) := by
  have c : Conv old fresh := (Conv.red (delayRed K ident)).trans (.symm (.red (delayRed s s)))
  exact .pi (.same _) (.app .var (Patch.up (.stop availableFresh c)))

theorem frameReduction {A B b : Term} (n : NF A)
    (h : Red (delay A a) (delay B b)) : A = B := by
  obtain ⟨_, _, l, _, w | ⟨_, _, rfl, t⟩⟩ := Root.fromApp h
  · rw [← (Tm.app.inj w).1] at l
    obtain ⟨_, _, eq, d, _⟩ := Root.fromLam l
    rw [n.frozen d] at eq
    exact (Tm.lam.inj eq).1.symm
  · obtain ⟨_, _, eq, _, d⟩ := Root.fromLam l
    obtain ⟨rfl, rfl⟩ := Tm.lam.inj eq
    have z := (d.sub _).trans t
    rw [← inst, inst_ren_succ] at z
    obtain ⟨_, _, e, _⟩ := z.pi_inv
    cases e

theorem readVar {Z : Term} (r : Red (app (var 0) (sh X)) Z) :
    ∃ Y, Z = app (var 0) Y ∧ Red (sh X) Y := by
  obtain ⟨_, _, l, k, q⟩ := Root.fromApp r
  cases NF.var.frozen l
  rcases q with rfl | ⟨_, _, e, _⟩
  · exact ⟨_, rfl, k⟩
  · cases e

theorem pull (r : Red (use X) (use Y)) : Red X Y := by
  obtain ⟨_, _, eq, _, b⟩ := r.pi_inv
  obtain ⟨_, rfl, g⟩ := readVar b
  have e := (Tm.app.inj (Tm.pi.inj eq).2).2
  rw [← e] at g
  have h := g.ren Nat.pred
  rw [Thin.lower, Thin.lower] at h
  exact h

theorem incomparable : (¬ Red (use old) (use fresh)) ∧ (¬ Red (use fresh) (use old)) := by
  constructor
  · intro r
    cases frameReduction (A := K) (B := s) (.pi .sort .sort) (pull r)
  · intro r
    cases frameReduction (A := s) (B := K) .sort (pull r)

theorem dependent (X A B : Term) : ¬ Red (use X) (arr A B) := by
  intro r
  obtain ⟨_, _, eq, _, b⟩ := r.pi_inv
  obtain ⟨_, rfl, _⟩ := readVar b
  have e := (Tm.pi.inj eq).2
  cases B with
  | app g a =>
    have v := (Tm.app.inj e).1
    cases g <;> cases v
  | _ => cases e

theorem noNormalUse (X : Term) (d : Red X common) : FailedReturn.NoNormal (use X) := by
  intro V r n
  have u : Red (use X) (use common) := .pi .refl (.app .refl (d.ren _))
  have t := n.down ((Conv.red u).symm.trans (.red r))
  obtain ⟨_, _, rfl, _, b⟩ := t.pi_inv
  obtain ⟨_, rfl, v⟩ := readVar b
  have g := v.ren Nat.pred
  rw [Thin.lower] at g
  obtain ⟨_, _, eq, _, y⟩ := g.pi_inv
  cases n with
  | pi _ m =>
    cases m with
    | app _ p _ =>
      have k := p.ren Nat.pred
      rw [eq] at k
      cases k with
      | pi _ w =>
        have z := y.ren Nat.pred
        rw [Thin.lower] at z
        exact noNormal 1 z (w.ren _)

/-- The function is a variable at the changed dependent declaration.
    Its assignment cannot reduce back to the source. -/
theorem exampleCall :
    (¬ R P [use fresh] (var 0) (sh (use old))) ∧
    (∃ V, R P [use fresh] (lam s (app (var 1) ident)) V) := by
  have u := useTyped (delayTyped kind idTyped)
  have v := useTyped (delayTyped sortStar sortStar)
  constructor
  · intro x
    have t := (Pair.varInv x .zero).ren Nat.pred
    unfold sh at t
    rw [Thin.lower, Thin.lower] at t
    exact incomparable.2 t
  · have x : R P [use old] (app (var 0) ident) (app ident old) := by
      have g := Has.start u
      rw [NormalTelescope.closedRen u] at g
      have y := Has.wk idTyped u
      rw [NormalTelescope.closedRen idTyped, NormalTelescope.closedRen kind] at y
      have w := Has.app g y
      change R P _ _ (app ident ((sh old).inst ident)) at w
      rwa [inst_ren_succ] at w
    have a : R P [] (app ident old) s := .app (B := s) idTyped (delayTyped kind idTyped)
    have b : R P [use old] (lam s (app (var 1) ident)) (arr s (app ident old)) := by
      have l := Has.wk sortStar u
      have m := Has.wk x l
      have c := Has.wk a u
      rw [NormalTelescope.closedRen a] at c
      exact .abs (s := ()) m (.prod l (.wk c l) trivial)
    obtain ⟨_, _, k⟩ := move (range _ _) (.one changed) v b
    exact ⟨_, k⟩

end FrontierResearch.DependentDomain.Control
