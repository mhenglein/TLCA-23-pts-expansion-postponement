import FrontierResearch.NormalReturnCriterion
import FrontierResearch.NormalReturnControl
import FrontierResearch.LiteralIdentityControl

namespace FrontierResearch.NormalReturn.Control
open Tm Regular
open RequestSupport.Control (P e)
open ExtraArgument.Fixed (NF)
open LambdaInput (Cofinal)
open LiteralIdentity.Control (J G b second)
open LiteralIdentity (I)

theorem arrows : Chain F := by
  have p : SortWitness.NoPi e := by intro _ _ r; cases r.fromSort
  exact .step .sort p (.leaf .sort p)

/-- The C086 obstruction to lifting a second redex. The new
    translation reaches e even though its source is normal. -/
theorem exposed :
    R P [] J G ∧ NF J ∧ ¬ Ready J ∧ R P [] (pi G b) e ∧
    Cofinal P [] (pi G b) ∧ tr one (single J) b = e ∧
    Cofinal P [] (b.inst J) := by
  obtain ⟨j, v, _, x, n, _⟩ := second
  have z : R P [] e e := .ax trivial
  have f : R P [] F e := .prod z (.wk z z) trivial
  have g : R P [] G e := .prod f (.wk f f) trivial
  have h : R P [] (pi G b) e := .prod g x trivial
  have w : NF F := arrows.normal
  have c : Cofinal P [] (pi G b) := by
    intro V d
    cases (NF.pi (NF.pi w w) n).frozen d
    exact ⟨_, _, .refl, h⟩
  refine ⟨j, v, ?_, h, c, rfl, identity arrows j c⟩
  intro r
  cases r with
  | stop u => exact u rfl
  | more _ _ k =>
    have y : Ready (lam e (app (var 0) (var 0))) := k id _
    cases y with
    | stop u => exact u rfl
    | more _ u _ => exact u (Or.inl rfl)

/-- A checked change of declaration. The lambda returned by the
    identity does not accept e at its original annotation in R. -/
theorem changed :
    let L := app (lam e e) e
    let j := lam L (var 0)
    R P [] j F ∧ (¬ R P [] e L) ∧ R P [] (call true j e) e := by
  intro L j
  have z : R P [] e e := .ax trivial
  have f : R P [] F e := .prod z (.wk z z) trivial
  have l : R P [] L e := .app (.abs (s := false) (.wk z z) f) z
  have q : Red L e := .beta
  have i : R P [] j F :=
    .reduce rfl (.abs (.start l) (.prod (u := false) l (.wk l l) trivial)) (.pi q (q.ren _))
  refine ⟨i, ?_, chainCall (.rest arrows) f i z⟩
  intro h
  have inv {Γ T} (d : R P Γ e T) : ∃ s, T = sort s := by
    generalize eq : e = m at d
    induction d with
    | ax => exact ⟨_, rfl⟩
    | @wk _ m _ _ _ _ _ ih _ =>
      cases m with
      | sort =>
        obtain ⟨_, rfl⟩ := ih eq
        exact ⟨_, rfl⟩
      | _ => cases eq
    | reduce _ _ r ih =>
      obtain ⟨_, rfl⟩ := ih eq
      exact ⟨_, r.fromSort⟩
    | conv h => cases h
    | _ => cases eq
  obtain ⟨_, bad⟩ := inv h
  unfold L at bad
  cases bad

end FrontierResearch.NormalReturn.Control
