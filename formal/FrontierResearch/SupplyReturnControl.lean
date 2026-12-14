import FrontierResearch.SupplyReturnReduction

namespace FrontierResearch.SupplyReturn.Control
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalReturn (Ready Fits arr)
open NormalTelescope (Tel Supply Blocks starRules dummy dummySort genericFive)
open NormalTelescope.Control (idArg)
open NormalTelescope.Control renaming D → unary
open HeadCall (CanType)
open SortArgument (five)
open Delay (star P)

theorem callsProduct {A B T b : Tm Unit} (g : Demand.Uses 0 b)
    (h : Fits (lam (pi A B) b) T) (x : ∃ C, T = pi (pi A B) C) : False := by
  cases h with
  | first _ z _ => exact z g
  | rest u =>
    obtain ⟨_, rfl⟩ := x
    cases u with
    | leaf _ z => exact z .refl
    | step _ z _ => exact z .refl

/-- A rank-two input calls its parameter. Substituting this in the
    new declaration leaves a redex after one complete development. -/
def twice := pi unary star
def applyToSort := lam unary (app (var 0) star)
def callId := app (var 0) idArg
def src := [dummy () callId, twice]
def args := lift (fun _ => applyToSort)

theorem higher : Simple 2 twice ∧ ¬ Ready applyToSort ∧
    (∀ T, Conv T twice → ¬ Fits applyToSort T) ∧
    tr 2 NormalReturn.one (single applyToSort) callId = star ∧
    Tel P src ∧ Blocks P src [unary] args ∧ Late P src [unary] args ∧
    Before 1 src args ∧ CanType P src (five ()) ∧ CanType P [unary] (five ()) := by
  have x : R P [] star star := .ax trivial
  have y : R P [] unary star := .prod x (.wk x x) trivial
  have f : R P [] twice star := .prod y (.wk x y) trivial
  have q : R P [] applyToSort twice := .abs (.app (.start y) (.wk x y)) f
  have a : R P [] idArg unary := .abs (.start x) y
  have u : R P [twice] callId star := .app (.start f) (.wk a f)
  have n : NF unary := .pi .sort .sort
  have h : NF callId := .app .var (.lam .sort .var) (by intro _ _ g; cases g)
  have w : Simple 0 star := .leaf .sort (by intro _ _ r; cases r.fromSort)
  have l : Simple 2 twice := Simple.arrow (Simple.arrow w w.raise) w.raise.raise
  have d : Supply P [twice] [] (fun _ => applyToSort) := by
    refine ⟨valid q, fun _ _ => .lam n (.app .var .sort (by intro _ _ g; cases g)), ?_⟩
    intro i U g
    cases g with
    | zero => exact ⟨_, q, .red .refl⟩
    | succ z => cases z
  have t : Tel P src :=
    .cons (.cons .nil l.nf f) (.pi .sort (h.ren _)) (dummySort starRules u)
  have b : Blocks P src [unary] args :=
    .more (.base d) y (.symm (.red (.pi .refl (.trans .beta .beta))))
  have k : Before 1 src args := by
    intro i T g e
    cases g with
    | zero => cases e
    | succ g =>
      cases g with
      | zero => exact ⟨twice, .red .refl, .inr (.inr ⟨_, l⟩)⟩
      | succ z => cases z
  have v : CanType P src (five ()) := ⟨_, genericFive starRules u⟩
  refine ⟨l, ?_, ?_, rfl, t, b, late t b.supply ?_, k, v, fixedFive starRules t b k v⟩
  · intro r
    cases r with
    | stop z => exact z rfl
    | more _ z _ => exact z (.inl rfl)
  · intro T c r
    cases r.normal.frozen (l.nf.down c)
    exact callsProduct (b := app (var 0) star) (Or.inl rfl) r ⟨_, rfl⟩
  · intro g
    have r : Red unary (pi star (app idArg star)) := Pair.varInv (g .zero) .zero
    cases n.frozen r

end FrontierResearch.SupplyReturn.Control
