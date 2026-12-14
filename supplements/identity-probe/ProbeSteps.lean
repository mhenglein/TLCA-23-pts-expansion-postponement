import ProbeAlign

namespace FrontierResearch.IdentityProbe
open Tm Regular Root Spines Alternating IdentityEdge
open FirstGap (Upper Lower)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H body)
open ContextStep (sh)
open PredicateUse (count uses)
open HeadCall (Recover)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {Γ Δ : List (Tm S)}
  {X Y A B T U f d k i m n a b c g h : Tm S}

open UpperCall (tag)

def one (e : S) (T f d : Tm S) := app (app (app (identity e) (tag e T)) f) d
def two (e : S) (T f d : Tm S) := app (app (lam (tag e T) (var 0)) f) d

/-- Keep track of the outer redexes but allow arbitrary reductions
    under all binders and inside each of the three inputs. -/
inductive Stage (e : S) (T f d : Tm S) : Tm S → Prop where
  | entry : Stage e T f d (app (bridge e T f d) (identity e))
  | first : Stage e T f d (one e T f d)
  | second : Stage e T f d (two e T f d)
  | call : Stage e T f d (app f d)

def Early (e : S) (T f d m : Tm S) :=
  ∃ X g h, Red T X ∧ Red f g ∧ Red d h ∧ Stage e X g h m

theorem Input.stages (r : Rules P e) (x : Input P Γ e T f d)
    (y : Stage e T f d m) : R P Γ m (sort e) := by
  obtain ⟨_, t⟩ := x.domain
  have i := anywhere (ClosedReturn.fixed r).2.2.2 (valid t)
  have a := UpperCall.piSort r t
  cases y with
  | entry => exact .app (B := sort e) (x.typed r) i
  | first => exact .app (B := sort e) (ClosedReturn.applyId i a x.fn) x.arg
  | second =>
    have j := Has.app (Has.abs (.start a) (.prod a (.wk a a) (r.rule _))) x.fn
    rw [inst_ren_succ] at j
    exact .app (B := sort e) j x.arg
  | call => exact .app (B := sort e) x.fn x.arg

theorem Stage.move (v : Stage e T f d m) (p : Red T X) (q : Red f g) (u : Red d h) :
    ∃ n, Red m n ∧ Stage e X g h n := by
  have j : Red (tag e T) (tag e X) := .pi p .refl
  cases v with
  | entry => exact ⟨_, .app (.lam .refl (bodyStep p q u)) .refl, .entry⟩
  | first => exact ⟨_, .app (.app (.app .refl j) q) u, .first⟩
  | second => exact ⟨_, .app (.app (.lam j .refl) q) u, .second⟩
  | call => exact ⟨_, .app q u, .call⟩

theorem Early.recover (r : Rules P e) (x : Input P Γ e T f d) (y : Early e T f d m) :
    ∃ n, Red m n ∧ R P Γ n (sort e) := by
  obtain ⟨_, _, _, p, q, u, j⟩ := y
  obtain ⟨_, _, _, a, b, c, z⟩ := align r x p q u
  obtain ⟨_, l, k⟩ := j.move a b c
  exact ⟨_, l, z.stages r k⟩

end FrontierResearch.IdentityProbe
