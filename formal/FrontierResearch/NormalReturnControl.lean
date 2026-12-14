import FrontierResearch.NormalReturnCofinal
import FrontierResearch.LambdaInputControl

namespace FrontierResearch.NormalReturn.Control
open Tm Regular
open RequestSupport.Control (P e)
open ExtraArgument.Fixed (NF)
open LambdaInput (Cofinal)

def dup := lam e (pi (var 0) (var 1))
def F := pi e e
def B := app (var 0) e
def W := pi F B

theorem copies : Ready dup :=
  unary .sort (by simp [Demand.Uses]) (by intro _ _ eq; cases eq) (by intro eq; cases eq)

/-- Both occurrences survive, one under a dependent product binder.
    All positive premises of AtLambda hold at lo = 0. The normal result is sorted. -/
theorem success :
    NF (app (var 0) dup) ∧ R P [W] (var 0) W ∧ R P [W] dup F ∧
    R P [W] W e ∧ Cofinal P [W] W ∧ Red (B.inst dup) F ∧ NF F ∧
    R P [W] F e ∧ tr one (single dup) B = F := by
  have z : R P [] e e := .ax trivial
  have v : R P [] F e := .prod z (.wk z z) trivial
  have b : R P [F] B e := .app (.start v) (.wk z v)
  have w : R P [] W e := .prod v b trivial
  have x : R P [W] W e := .wk w w
  have nc : NF (pi (var 0 : Tm Bool) (var 1)) := .pi .var .var
  have f : NF F := .pi .sort .sort
  have nw : NF W := .pi f (.app .var .sort (by intro _ _ eq; cases eq))
  have c : Cofinal P [W] W := by
    intro V r
    cases nw.frozen r
    exact ⟨_, _, .refl, x⟩
  have y : R P [e] (var 0) e := .start z
  have d : R P [] dup F := .abs (s := false) (.prod y (.wk y y) trivial) v
  have u : R P [W] dup F := .wk d w
  have r : Red (B.inst dup) F := .beta
  have n : NF dup := .lam .sort nc
  exact ⟨.app .var n (by intro _ _ eq; cases eq), .start w, u, x, c, r, f,
    exactSort u n copies (B := B) c r f (Subject.sound (instantiate (below b w) u)), rfl⟩

/-- An open term, two leading lambdas, and an ignored first input. -/
theorem openTwo :
    Ready (lam e (lam e (app (var 2) (var 0)))) ∧
    tr one (single (lam e (lam e (app (var 2) (var 0))))) (app (app (var 0) e) e) =
      app (var 0) e := by
  refine ⟨.more .sort (by simp [Demand.Uses, e]) ?_, rfl⟩
  intro ρ a
  change Ready (lam e (app (var (ρ 0 + 1)) (var 0)))
  exact unary .sort (by simp [Demand.Uses]) (by intro _ _ q; cases q)
    (by intro q; cases q)

/-- Without the condition on function occurrences the development
    comparison itself can fail. The instance still reduces to the R-sorted sort e. -/
theorem applied :
    let a := lam F (app (var 0) e)
    let m := app (var 0) (lam e (var 0))
    R P [] a (pi F e) ∧ R P [pi F e] m e ∧ NF a ∧ NF m ∧
    ¬ Ready a ∧ ¬ Red (dev (tr one (single a) m)) (tr one (single a) (dev m)) ∧
    Red (m.inst a) e ∧ R P [] e e := by
  intro a m
  have z : R P [] e e := .ax trivial
  have v : R P [] F e := .prod z (.wk z z) trivial
  have w : R P [] (pi F e) e := .prod v (.wk z v) trivial
  have d : R P [] a (pi F e) :=
    .abs (s := false) (.app (.start v) (.wk z v)) w
  have i : R P [] (lam e (var 0)) F := .abs (s := false) (.start z) v
  have f : NF F := .pi .sort .sort
  have n : NF a := .lam f (.app .var .sort (by intro _ _ q; cases q))
  refine ⟨d, .app (.start w) (.wk i w), n,
    .app .var (.lam .sort .var) (by intro _ _ q; cases q), ?_, ?_, .trans .beta .beta, z⟩
  · intro h
    unfold a at h
    cases h with
    | stop h => exact h rfl
    | more _ h _ => exact h (Or.inl rfl)
  · change ¬ Red e (app (lam e (var 0)) e)
    intro r
    cases r.fromSort

end FrontierResearch.NormalReturn.Control
