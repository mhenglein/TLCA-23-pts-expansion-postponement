import FrontierResearch.FailedReturnPolicy
import FrontierResearch.RequestSupportControl
import FrontierResearch.PairWitness.Controls

namespace FrontierResearch.FailedReturn.Control
open Tm Regular RequestSupport LocalBodies
open ExtraArgument.Fixed (NF)
open RequestSupport.Control (P e H K)

def input : Tm Bool := app (var 1) (var 0)
def idType : Tm Bool := app (lam e (var 0)) (var 0)
def family : Tm Bool := pi e idType

theorem traces :
    Trace [e, family] input idType ∧ Trace [e, family] input (var 0) ∧
    idType ≠ var 0 ∧ Red idType (var 0) := by
  have l : Trace [e, family] (var 1) family := .head (.succ .zero)
  have r : Red idType (var 0) := .beta
  exact ⟨.arg (a := var 0) (B := idType) l .refl,
    .arg (a := var 0) (B := var 0) l (.pi .refl r), (by intro h; cases h), r⟩

/-- Even a normal applied variable with two traces and an actual R
    assignment can fail the prefix test without any failed return. -/
theorem returns :
    NF (lam e input) ∧ Site [family] 0 (lam e input) [e, family] 1 input ∧
    ¬ Call 1 input ∧ R P [e, family] input (var 0) ∧
    R P [family] (lam e input) H ∧ Returns P [e, family] input ∧
    (∀ C q, ¬ Failure P [e, family] input C q) := by
  have z : R P [] e e := .ax trivial
  have a : R P [e] e e := .wk z z
  have w : R P [e] (lam e (var 0)) (K e) :=
    .abs (s := false) (.start a) (.prod a (.wk a a) trivial)
  have y : R P [e] idType e := .app w (.start z)
  have g : R P [] family e := .prod z y trivial
  have x : R P [family] e e := .wk z g
  have d : R P [e, family] (var 0) e := .start x
  have f : R P [e, family] (var 1) family := .wk (.start g) x
  have u : R P [e, family] input (var 0) :=
    .app (.reduce rfl f (.pi .refl traces.2.2.2)) d
  have h : Returns P [e, family] input := by
    apply traceBody traces.2.1 id (fun _ _ => .refl)
    intro V r
    cases NF.var.frozen r
    exact variableTerm
  refine ⟨.lam .sort (.app .var .var (by intro _ _ g'; cases g')), .here, ?_, u,
    .abs (s := false) u (.prod x d trivial), h, ?_⟩
  · intro c
    cases c with
    | arg _ a' =>
      obtain ⟨_, r, o⟩ := a'
      cases NF.var.frozen r
      cases changed (i := 0) (by decide) o
  · intro C q bad
    obtain ⟨_, _, _, _, eq, dom, rule⟩ := bad.binder
    obtain ⟨_, r, v⟩ := h eq dom rule bad.body bad.sorted
    exact bad.blocked r v

section
open PairWitness PairWitness.Controls PairWitness.Stages

/-- Failure to normalize on its own is consistent with a direct R sorting. -/
theorem noForm (i : Nat) :
    NoNormal (J (stage e i)) ∧ R Q [] (J (stage e i)) E := by
  obtain ⟨_, _, j, _⟩ := setup (sorted spec i)
  refine ⟨?_, j⟩
  intro V r h
  obtain ⟨_, u, ne⟩ := noNormal r
  exact ne (h.frozen u)

end
end FrontierResearch.FailedReturn.Control
