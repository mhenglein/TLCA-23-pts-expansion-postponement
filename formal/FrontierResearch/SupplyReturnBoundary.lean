import FrontierResearch.SupplyReturnControl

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

def tailType := pi (var 0 : Tm Unit) (var 1)
def poly := pi star tailType
def ident := lam star (lam (var 0) (var 0))
def useBoth := app (app (var 0) star) star
def problem := [dummy () useBoth, poly]
def images := lift (fun _ => ident)

theorem dependentTail (X : Tm Unit) : tailType ≠ X.ren Nat.succ := by
  intro e
  cases X with
  | pi A B =>
    have g := (Tm.pi.inj e).1
    cases A <;> cases g
  | _ => cases e

theorem excluded : ¬ Allowed ident poly := by
  have n : NF poly := .pi .sort (.pi .var .var)
  rintro ⟨_, h, r | r | ⟨i, t⟩⟩
  · cases r with
    | stop z => exact z rfl
    | more _ _ k =>
      have w : Ready (lam star (var 0)) := k id star
      cases w with
      | stop z => exact z rfl
      | more _ _ l =>
        have t : Ready (lam star (app (var 0) (var 0))) := l id _
        cases t with
        | stop z => exact z rfl
        | more _ z _ => exact z (Or.inl rfl)
  · cases n.frozen (r.normal.down h)
    obtain ⟨_, eq, _⟩ := Fits.tail r
    exact dependentTail _ eq
  · cases n.frozen (t.nf.down h)
    cases i with
    | zero => exact t.base .refl
    | succ i =>
      obtain ⟨_, _, eq, _⟩ := t.arrowParts
      exact dependentTail _ eq

/-- The one-development lookup fails and the oldest parameter
    cannot be removed by either method. A right chain repairs this lookup. -/
theorem boundary : Tel P problem ∧ Blocks P problem [unary] images ∧
    (Critical P problem [unary] images ∧ ¬ Quick problem images ∧ Late P problem [unary] images) ∧
    Covered P problem [unary] images ∧ CanType P problem (five ()) ∧
    CanType P [unary] (five ()) := by
  have x : R P [] star star := .ax trivial
  have y : R P [] unary star := .prod x (.wk x x) trivial
  have a : R P [star] (var 0) star := .start x
  have v : R P [star] tailType star := .prod a (.wk a a) trivial
  have f : R P [] poly star := .prod x v trivial
  have q : R P [] ident poly := .abs (.abs (.start a) v) f
  have u : R P [poly] useBoth star := .app (.app (.start f) (.wk x f)) (.wk x f)
  have n : NF unary := .pi .sort .sort
  have h : NF useBoth := .app (.app .var .sort (by intro _ _ g; cases g))
    .sort (by intro _ _ g; cases g)
  have d : Supply P [poly] [] (fun _ => ident) := by
    refine ⟨valid q, fun _ _ => .lam .sort (.lam .var .var), ?_⟩
    intro i U g
    cases g with
    | zero => exact ⟨_, q, .red .refl⟩
    | succ z => cases z
  have t : Tel P problem :=
    .cons (.cons .nil (.pi .sort (.pi .var .var)) f) (.pi .sort (h.ren _)) (dummySort starRules u)
  have b : Blocks P problem [unary] images :=
    .more (.base d) y (.symm (.red (.pi .refl (.trans (.app .beta .refl) .beta))))
  refine ⟨t, b, ⟨?_, ?_, late t b.supply ?_⟩, ?_, ⟨_, genericFive starRules u⟩,
    ⟨_, genericFive starRules x⟩⟩
  · rcases firstOrCritical t b with o | o
    · exact (excluded (o (.succ .zero) rfl)).elim
    · exact o
  · intro w
    have c : Cut problem images images := by
      refine ⟨fun _ _ => rfl, ?_⟩
      rintro (_ | i) l
      · rfl
      · simp [problem] at l; omega
    have z : NF (pi star (app idArg star)) := w c .zero
    have r : Red (pi star (app idArg star)) unary := .pi .refl .beta
    cases z.frozen r
  · intro g
    have r : Red unary (pi star (app idArg star)) := Pair.varInv (g .zero) .zero
    cases n.frozen r
  · intro i T l
    cases l with
    | zero =>
      have r : Right unary := Right.arrow NF.sort (.leaf NF.sort (by intro _ _ p; cases p.fromSort))
      exact .inr ⟨unary, (), .red (.pi .refl (.trans (.app .beta .refl) .beta)), r, .wk y y, .start y⟩
    | succ l =>
      cases l with
      | zero => exact .inl (.wk q y)
      | succ z => cases z

end FrontierResearch.SupplyReturn.Control
