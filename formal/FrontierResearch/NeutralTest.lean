import FrontierResearch.NeutralCase
import FrontierResearch.ChangeTest
import FrontierResearch.ManySorts

namespace FrontierResearch.NeutralTest
open Tm Regular SortWitness NeutralSubst ResultTail

section
open Delay (P star)
open Probe (W V)
open Probe.Control (Γ₄)

private theorem sortedV : R P Γ₄ V star := by
  obtain ⟨s, x⟩ := ProductHead.previous Probe.Control.premises.2.2
  cases s
  exact .wk x x

theorem inert : NoPi (V : Tm Unit) ∧ NoSort (V : Tm Unit) := by
  constructor
  · intro _ _ r; cases Probe.neutral r
  · intro _ r; cases Probe.neutral r

theorem probe :
    R P Γ₄ (var 0) V ∧ (¬ R P Γ₄ (var 0) W) ∧
    (¬ TypeChange.Change (W : Tm Unit) V) ∧
    (∃ Z, Red (W : Tm Unit) Z ∧ R P Γ₄ (var 0) Z) := by
  have w := Probe.Control.premises.1
  have v := Probe.Control.premises.2.2
  have r : Red (W : Tm Unit) V := .beta
  refine ⟨v, fun h => ChangeTest.typedLimit.2.2 ⟨_, .same _, h⟩,
    fun h => ChangeTest.typedLimit.2.2 ⟨_, h, v⟩, ?_⟩
  have d := substitute inert.1 sortedV (.red r) (.start w) v
  rwa [inst_ren_succ] at d

private def sh (t : Tm Unit) := t.ren Nat.succ

/-- A type with a neutral application at its end, below two products. -/
private def wrap (A : Tm Unit) := pi star (pi star (sh (sh A)))

private theorem wrapped {Γ : List (Tm Unit)} {A : Tm Unit} (h : R P Γ A star) :
    R P (A :: Γ) (lam star (lam star (var 2))) (wrap (sh A)) := by
  have u : R P (A :: Γ) star star := (valid h).extend h |>.sorts trivial
  have w : R P (star :: A :: Γ) star star := .wk u u
  have y : R P (star :: star :: A :: Γ) (sh (sh (sh A))) star := .wk (.wk (.wk h h) u) w
  have g : R P (star :: A :: Γ) (pi star (sh (sh (sh A)))) star := .prod w y trivial
  exact .abs (.abs (.wk (.wk (.start h) u) w) g) (.prod (u := ()) u g trivial)

theorem twice :
    NeutralCase.Twice P Γ₄ Probe.Control.call ∧
    HeadCall.Recover P Γ₄
      ((lam star (lam star (var 2))).inst Probe.Control.call) := by
  have input := Probe.Control.input
  have c : Conv (V : Tm Unit) W := (Conv.red (show Red W (V : Tm Unit) from .beta)).symm
  have w : NeutralCase.Twice P Γ₄ Probe.Control.call :=
    ⟨_, _, input.2, probe.1, _, sortedV⟩
  exact ⟨w, NeutralCase.recover (wrapped Probe.Control.premises.1)
    input.1 (.red .refl) (transferPi inert.1 c) (transferSort inert.2 c) w⟩

theorem nested :
    R P (W :: Γ₄) (lam star (lam star (var 2))) (wrap (sh W)) ∧
    (∃ Z, Red (wrap (sh W)) Z ∧ R P (V :: Γ₄) (lam star (lam star (var 2))) Z) ∧
    (∃ Z, Red (wrap W) Z ∧ R P Γ₄ (lam star (lam star (var 2))) Z) := by
  have d := wrapped Probe.Control.premises.1
  have r : Red (W : Tm Unit) V := .beta
  refine ⟨d, move inert.1 sortedV (.red r) d, ?_⟩
  have g := substitute inert.1 sortedV (.red r) d probe.1
  have e : wrap (sh W) = sh (wrap W) := rfl
  rw [e, show sh (wrap W) = (wrap W).ren Nat.succ from rfl, inst_ren_succ] at g
  exact g

end

section
open ManySorts

/-- Y has sort 0, but its reduct z can also have sort 1. The product
    required by the lambda uses that latter sort. -/
theorem literal :
    R P [z] subject target ∧ R P [Y] subject target ∧
    ¬ R P [Y] subject (pi one Y) := by
  have d : R P [] z z := .ax (.inl ⟨rfl,rfl⟩)
  have o : R P [] one (sort 2) := .ax (.inr (.inr ⟨rfl,rfl⟩))
  have j : R P [] z one := .ax (.inr (.inl ⟨rfl,rfl⟩))
  have a : R P [z] one (sort 2) := .wk o d
  have q : R P [one,z] z one := .wk (.wk j d) a
  have g : R P [z] subject target :=
    .abs (.wk (.start d) a) (.prod a q (.inr ⟨rfl,rfl,rfl⟩))
  have r : Red Y z := .beta
  have p : NoPi z := by intro _ _ k; cases k.fromSort
  obtain ⟨_, u⟩ := ProductHead.previous setup
  obtain ⟨_, l, h⟩ := move (transferPi p (Conv.red r).symm) u (Conv.red r).symm g
  obtain ⟨_, _, rfl, i, j⟩ := l.pi_inv
  cases i.fromSort
  cases j.fromSort
  exact ⟨g, h, fun k => noImage k rfl⟩

end

section
open ChangeTest (A X)

/-- Arbitrary product endpoints would invalidate product inversion:
    related types can have different domains. -/
theorem limit :
    R Delay.P [] X Delay.star ∧ Tail X A X ∧
    ¬ ∃ C, X = pi ChangeTest.L C := by
  obtain ⟨s, x⟩ := ProductHead.previous ChangeTest.strict.2.1
  cases s
  refine ⟨x, .endAt (.red ChangeTest.strict.2.2.1.red), ?_⟩
  rintro ⟨_, e⟩
  cases e

def body : Tm Unit := app (lam Delay.star (var 0)) (var 0)

/-- Even with identical domains, the product's codomain need not be
    related at the shifted endpoint if a product endpoint is permitted. -/
theorem sameDomain :
    R Delay.P [] (pi Delay.star body) Delay.star ∧
    Tail X (pi Delay.star body) X ∧ ¬ Tail (X.ren Nat.succ) body (var 0) := by
  have e : R Delay.P [] Delay.star Delay.star := .ax trivial
  have z := Has.start e
  have y : R Delay.P [Delay.star] Delay.star Delay.star := .wk e e
  have a : R Delay.P [Delay.star] body Delay.star :=
    .app (B := Delay.star) (.abs (.start y) (.prod (u := ()) y (.wk y y) trivial)) z
  have d : Red body (var 0) := .beta
  refine ⟨.prod e a trivial, .endAt (.red (.pi .refl d)), ?_⟩
  intro t
  cases t

end
end FrontierResearch.NeutralTest
