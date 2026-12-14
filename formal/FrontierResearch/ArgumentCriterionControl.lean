import FrontierResearch.ArgumentCriterionSort
import FrontierResearch.StationaryArgumentTyping

namespace FrontierResearch.ArgumentCriterion
open Tm Regular PrefixCalls VariableArgument StationaryArgument
open PrefixCalls.Control (wide slim locked unstable)
universe u
variable {S : Type u} {P : Spec S} {e : S}

def exampleArg (e : S) := app (lam (sort e) (var 0)) (var 0)

/-- The argument is open, has a proper step, and still passes the fixed test. -/
theorem proper (ax : P.ax e e) (ru : P.rule e e e) :
    R P [sort e] (exampleArg e) (sort e) ∧
    Walk 0 (exampleArg e) (var 0) ∧ ¬ Inert (exampleArg e) ∧
    Test P [sort e] e (exampleArg e) := by
  have s : R P [] (sort e) (sort e) := .ax ax
  have t := Has.wk s s
  have d : R P [sort e] (exampleArg e) (sort e) :=
    .app (B := sort e) (.abs (.start t) (.prod t (.wk t t) ru)) (.start s)
  have w : Walk 0 (exampleArg e) (var 0) :=
    Walk.contract .nil (A := sort e) (fun _ _ _ r => r.fromSort) (var 0) (var 0)
  exact ⟨d,w,(fun h => nomatch h.fixed w.red),
    (criterion ax ru d).1.mpr ⟨_,w,.var (Nat.zero_le _)⟩⟩

/-- Mere existence of a normal form is insufficient. -/
theorem product (r : ContextInput.Rules P e) :
    R P [] (wide e) (sort e) ∧ Red (wide e) (slim e) ∧
    BareResult.Bare (slim e) ∧ ¬ SequenceTest P [] e (wide e) := by
  refine ⟨(PrefixCalls.Control.formation r).1,PrefixCalls.Control.step e,
    .prod .sort (.prod (.prod .var .sort) (.prod .var (.prod .sort (.app .var .var)))),?_⟩
  intro g
  obtain ⟨_,p,h⟩ := g.stops
  cases Rigid.walk (locked e) p
  exact unstable e h

open StationaryArgument.Lambda (H B C small smallBare closedT expose normal)

/-- Repeating the changes does not repair the closed normal lambda. -/
theorem lambda (e : S) (P : Spec S) :
    Stops (H e) ∧ ¬ Transfer (H e) ∧
    ¬ ∃ U, Run ((B e).inst (H e)) U ∧ R P [small e] (app (var 0) (H e)) U := by
  have bad : ∀ {U}, Run ((B e).inst (H e)) U → Red ((C e).inst (H e)) U → False := by
    intro U p d
    have w := p.triple d
    change Walk 0 (call (closedT e)) Probe.V at w
    have red : Red (call (closedT e)) (call (wide e)) := .app (.lam (expose e) .refl) .refl
    obtain ⟨_,q,l⟩ := w.project red
    cases Probe.neutral l
    cases Rigid.walk (Rigid.call (locked e) (unstable e)) q
  refine ⟨⟨_,.nil,DelayedTree.Stable.top (normal e).frozen⟩,?_,?_⟩
  · intro h
    obtain ⟨_,_,eq,_,c⟩ := (StationaryArgument.Lambda.changed e).product
    cases eq
    obtain ⟨_,p,d⟩ := h c
    exact bad (.one p) d
  · rintro ⟨_,p,g⟩
    obtain ⟨_,_,f,_,l⟩ := Pair.appInv g
    cases (smallBare e).fixed (Pair.varInv f .zero)
    exact bad p l

end FrontierResearch.ArgumentCriterion
