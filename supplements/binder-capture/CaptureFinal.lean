import CapturePair
import CaptureStrict

/-! Even the comparison outside all raw calls is equivalent to
historical postponement in the two systems of C107. -/
namespace FrontierResearch.BinderCapture
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

open ContextStep (sh)
open TwinStream (Head)
open NeutralReflect (Generated)

open NormalTelescope (Rules ClosedSpecializes dummy)
open PredicateBinder (PairData Compare after)
open SingleChange (SomeSort)
open NeutralReflect (Covered)
open HeadDelivery (Reaches Call)
open TwoActual (Six)
variable {e : S} {I L v p₀ : Tm S} {lo : Nat}

open NormalReturn (arr)
open PredicateBinder (base testTy applyTo before delay both family predicate)
open NormalTelescope (anywhere closed closedRen arrSub)
variable {z : Tm S}

open NormalTelescope (system)
open PredicateBinder (Tests)
open ActualIdentity (Exact ident)

def Hard (e : S) (p₀ I L : Tm S) :=
  ¬ RawCall (app p₀ (after e)) ∧ Outside p₀ ∧ Outside (app p₀ (after e)) ∧
  Outside I ∧ Outside L

def Check (P : Spec S) (e : S) :=
  ∀ {p₀ I L}, PairData P e p₀ I L → Hard e p₀ I L → SomeSort P [] L

theorem hard (r : Rules P e) (A C a I L : Tm S) :
    Hard e (coupled e A C a) (barrier e I) (barrier e L) := by
  rw [shape r]
  have h := (PredicateBinder.normal e).2.1
  have k := observeOutside e h
  refine ⟨excludes r _ _ _ _ _ _, ?_, shellOutside r _ _ _ _ _ _,
    productOutside k, productOutside k⟩
  exact (shellOutside r _ _ _ _ _ _).function (.normal h)

theorem direct (r : Rules P e) (x : R P [] A (sort e)) (c : R P [A] C (sort t))
    (y : R P [] a Y) (k : Conv Y A) :
    ∃ p₀ I L, PairData P e p₀ I L ∧ Hard e p₀ I L ∧
      (SomeSort P [] L ↔ SomeSort P [] (C.inst a)) :=
  ⟨_, _, _, pair r x c y k, hard r A C a _ _,
    arrowIff r (observeSort r (both r).2)⟩

theorem impossibleCheck (r : Rules P e) (d : Exact P e lo) : ¬ Check P e := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, c, _⟩ := d
  obtain ⟨_, h⟩ := c.rest
  have k := c.step.one.red.trans h.red
  obtain ⟨_, _, _, v, g, w⟩ := direct r c.first c.body (ActualIdentity.identity r c.domain)
    (Conv.red k).symm
  exact fun j => TwoActual.noSort.mp c.plugged (w.mp (j v g))

theorem positive (r : Rules P e) :
    ∃ p₀ I L, PairData P e p₀ I L ∧ Hard e p₀ I L ∧ R P [] L (sort e) := by
  have x : R P [] (sort e) (sort e) := .ax r.ax
  have c : R P [sort e] (var 0) (sort e) := .start x
  exact ⟨_, _, _, pair r x c x (.red .refl), hard r _ _ _ _ _,
    arrowSort r (observeSort r (both r).2) x⟩

structure Result (P : Spec S) (e : S) (G : Prop) : Prop where
  hard : G ↔ Check P e
  raw : G ↔ Compare P e (fun p => ¬ RawCall (app p (after e)))
  openCase : G ↔ Compare P e (fun p => ¬ OpenCall P e p)
  other : ∀ lo, Six P e lo ↔ Compare P e (OpenCall P e)
  control : ∃ p₀ I L, PairData P e p₀ I L ∧ Hard e p₀ I L ∧ R P [] L (sort e)

theorem result {G : Prop} (r : Rules P e) (u : Tests P e (fun _ => True) G)
    (b : ¬ G → Exact P e lo) : Result P e G := by
  have no : Check P e → G := by
    intro h
    apply Classical.byContradiction
    intro k
    exact impossibleCheck r (b k) h
  have yes {p₀ I L : Tm S} (a : G) (v : PairData P e p₀ I L) : SomeSort P [] L :=
    u.compare.mp a v trivial
  refine ⟨⟨fun a {_ _ _} v _ => yes a v, no⟩, ⟨fun a {_ _ _} v _ => yes a v, ?_⟩,
    ⟨fun a {_ _ _} v _ => yes a v, ?_⟩, test r, positive r⟩
  · exact fun h => no (fun {_ _ _} v g => h v g.1)
  · exact fun h => no (fun {_ _ _} v g => h v (fun x => g.1 (raw x)))

theorem universal :
    Result system none (∀ (I : Type u) (Q : Spec I), EP Q) :=
  result NormalTelescope.rules (PredicateBinder.universal 0) (ActualIdentity.exactUniversal 0).mp

theorem single : Result Delay.P () (EP Delay.P) :=
  result NormalTelescope.starRules (PredicateBinder.single 0) (ActualIdentity.exactSingle 0).mp

end FrontierResearch.BinderCapture
