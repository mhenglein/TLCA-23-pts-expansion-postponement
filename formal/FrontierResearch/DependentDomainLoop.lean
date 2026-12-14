import FrontierResearch.DependentDomainSix
import FrontierResearch.PairWitness.Stages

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

/-- Use the Barthe–Coquand construction from Loop with a different
    final step, X ↦ ★ → X. There is no assumed fixed point equation. -/
def grow := lam s (arr s (var 0))
def initial :=
  lam U (lam (app (sigma (var 0)) delta)
    (lam (diag (var 1)) (app grow (call (var 0) (var 1)))))

def H : Nat → Term
  | 0 => initial
  | i+1 => plus (H i)

def tower (i : Nat) := call (C i) (H i)

theorem seed : R P [] (tower 0) s := Certify.certificate (k := 28) rfl

theorem left (i : Nat) : Loop.Left (C i) := by
  induction i with
  | zero => exact Loop.left
  | succ i t => exact Loop.nextLeft t

theorem right (i : Nat) (x y c : Term) :
    Red (app (app (app (H i) x) y) c) (app grow (call c y)) := by
  induction i generalizing x with
  | zero =>
    apply Red.trans (.app (.app .beta .refl) .refl)
    apply Red.trans (.app .beta .refl)
    refine Red.trans .beta ?_
    change Red (app grow (app (app (app c delta) ((y.ren Nat.succ).inst c)) (step c))) _
    rw [inst_ren_succ]
    exact .refl
  | succ i t =>
    apply Red.trans (.app (.app .beta .refl) .refl)
    change Red (app (app (app (((H i).ren Nat.succ).inst x) _) y) c) _
    rw [inst_ren_succ]
    exact t _

theorem unfoldTower (i : Nat) : Red (tower i) (arr s (tower (i+1))) := by
  apply Red.trans (.app (left i delta (H i)) .refl)
  apply Red.trans (right i Loop.omega (plus (H i)) (step (C i)))
  exact .beta

theorem ordinary (i : Nat) : D P [] (tower i) s := by
  induction i with
  | zero => exact Subject.sound seed
  | succ i t =>
    obtain ⟨_, y⟩ := codomain (Subject.reduction t (unfoldTower i))
    have z := instantiate y (show D P [] s s from .ax trivial)
    rw [inst_ren_succ] at z
    exact z

end FrontierResearch.DependentDomain.Control
