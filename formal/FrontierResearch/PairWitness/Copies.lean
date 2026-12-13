import FrontierResearch.PairWitness.Stream

namespace FrontierResearch.PairWitness.Stages
open Tm Regular
universe u
variable {S : Type u} {Q : Spec S} {e q r : S} {i : Nat} {U V X Y Z : Tm S}

/-- The two copies in the function type and the one in the identity
    annotation are independent, including their depths of unfolding. -/
def layer (e : S) (X Y Z : Tm S) :=
  pi (pi (pi X (up Y)) (sort e)) (app (var 0) (lam (up Z) (var 0)))

inductive Copy (e : S) : Nat → Tm S → Prop where
  | here {i : Nat} : Copy e i (stage e i)
  | more {i : Nat} {X Y Z : Tm S} : Copy e (i+1) X → Copy e (i+1) Y → Copy e (i+1) Z →
      Copy e i (layer e X Y Z)

theorem Copy.path (h : Copy e i U) : Red (stage e i) U := by
  induction h with
  | here => exact .refl
  | @more i _ _ _ _ _ _ l m n =>
    apply (unfoldStage e i).trans
    simp only [nextFrame, Loop.frame, Loop.arr, Loop.pow, Loop.s,
      Guard.changeSort, Guard.renames]
    exact .pi (.pi (.pi l (m.ren Nat.succ)) .refl)
      (.app .refl (.lam (n.ren Nat.succ) .refl))

variable (g : Gate Q e q r)
include g

private theorem layerSort {p : S} (rule : Q.rule e e p) (x : R Q [] X (sort e))
    (y : R Q [] Y (sort e)) (z : R Q [] Z (sort e)) (a : Conv X Z) (b : Conv Y Z) :
    R Q [] (layer e X Y Z) (sort p) := by
  have s := (valid x).sorts g.base
  have t := Has.prod x (.wk y x) g.self
  have k := Has.prod t (.wk s t) g.self
  have h := Has.abs (.start z) (.prod z (.wk z z) g.self)
  obtain ⟨_, l, m⟩ := a.join
  obtain ⟨_, j, w⟩ := b.join
  have d := (Red.pi l (j.ren Nat.succ)).ren Nat.succ
  have c := (Red.pi m (w.ren Nat.succ)).ren Nat.succ
  exact .prod k (.app (B := sort e) (.reduce rfl (.start k) (.pi d .refl))
    (.reduce rfl (.wk h k) c)) rule

theorem copies (h : Copy e i U) :
    R Q [] U (sort e) ∧ ∃ M, Red U M ∧ R Q [] M (sort q) := by
  induction h with
  | here => exact ⟨sorted g _, _, unfoldStage _ _, otherSort g _⟩
  | more a b c x y z =>
    have l := (Conv.red a.path).symm.trans (.red c.path)
    have m := (Conv.red b.path).symm.trans (.red c.path)
    exact ⟨layerSort g g.self x.1 y.1 z.1 l m, _, .refl,
      layerSort g g.other x.1 y.1 z.1 l m⟩

theorem independent (h : Copy e i U) (v : R Q [] V (sort q)) (c : Conv V U) :
    Answer Q (outer e r [] V) (W e r V) (up U) :=
  (exactTest g v (copies g h).1 c).mpr (copies g h).2

end FrontierResearch.PairWitness.Stages
