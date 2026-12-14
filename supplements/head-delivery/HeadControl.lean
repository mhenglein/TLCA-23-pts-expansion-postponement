import HeadPredicate
import HeadLoss

/-! A predicate outside the weak normalization test. The loop is
passed to the bound operator, and the after-path returns the loop itself. -/
namespace FrontierResearch.HeadDelivery.Control
open Tm Regular Loop Delay
open NormalTelescope (starRules Tel)
open PredicateBinder (base testTy predicate applyTo)
open ExtraArgument.Fixed (NF)
open PrincipalSupply (WN)
open NeutralReflect (Tree)
open NeutralReflect.Control (noForm shallowSeed)
open FixedPredicate (varStill)
open Delay (P)

def fn : Term := PredicateBinder.family () s (var 0)
def probe (m : Term) := predicate () s fn m
def template : Term := probe (var 1)

theorem top : R P [] s s := .ax trivial

theorem data : PredicateBinder.PairData P () (probe seed)
    (PredicateBinder.delay s seed) seed := by
  have v : R P [s] (var 0) s := .start top
  exact PredicateBinder.direct starRules top v Certify.typed (.red .refl)

theorem skeleton : R P [s] template (testTy ()) := by
  have b := PredicateBinder.baseSort starRules
  have x := Has.wk b top
  have eq : (base ()).ren Nat.succ = base () := NormalTelescope.closedRen b _
  rw [eq] at x
  have y : R P [base (), s] (var 0) (base ()) := by
    have u := Has.start x
    rwa [eq] at u
  have t := (valid y).sorts starRules.ax
  have h := PredicateBinder.familyTy starRules t (Has.start t)
  have v : R P [base (), s] (var 1) s := .wk (.start top) x
  have g := PredicateBinder.use y t h v (.red .refl)
  have w := Has.wk (PredicateBinder.testSort starRules) top
  rw [NormalTelescope.closedRen (PredicateBinder.testSort starRules)] at w
  exact .abs g w

theorem skeletonNF : NF template :=
  .lam (PredicateBinder.normal ()).1
    (PredicateBinder.applyNormal .sort (.lam .sort (.pi .sort .var)) .var 0)

theorem instanceOf {m : Term} (t : D P [] m s) (n : Tree m) :
    Closure P [] (probe m) (testTy ()) := by
  have g : MapTo P .ordinary [s] [] (Tm.single m) := by
    refine ⟨valid t, ?_⟩
    intro i A h
    cases h with
    | zero => exact t
    | succ h => cases h
  have z : Tel P [s] := .cons .nil .sort top
  have j : R P [s] (testTy ()) s := by
    have b := PredicateBinder.testSort starRules
    have h := Has.wk b top
    rwa [NormalTelescope.closedRen b] at h
  have cases' : ∀ {i A}, Lookup [s] i A →
      Closure P [] (Tm.single m i) (A.sub (Tm.single m)) := by
    intro i A h
    cases h with
    | zero => exact ofTree n t (Subject.sound top)
    | succ h => cases h
  have k := Closure.subst z j skeleton skeletonNF (PredicateBinder.normal ()).2.2.1 g cases'
  have l : (template.sub (Tm.single m)) = probe m := by
    change probe (m.ren Nat.succ) = _
    rw [ren_as_sub, NormalTelescope.scope t _ var (by intro i l; cases l), sub_id]
  rw [l, NormalTelescope.closed (PredicateBinder.testSort starRules)] at k
  exact k

theorem good : Test P () (probe seed) := by
  obtain ⟨m, u, n⟩ := shallowSeed
  have t := Subject.reduction (Subject.sound Certify.typed) u
  have tr : Tree m := by
    cases n with
    | nf x => exact .nf x
    | call f a => exact .app (.nf f) (.nf a)
  exact ⟨_, .lam .refl (.app .refl u), instanceOf t tr⟩

theorem noWeak : ¬ WN (probe seed) := by
  rintro ⟨_, l, n⟩
  obtain ⟨_, _, rfl, _, b⟩ := Root.fromLam l
  cases n with
  | lam _ u =>
    obtain ⟨_, _, g, a, k⟩ := Root.fromApp b
    rcases k with rfl | ⟨_, _, rfl, _⟩
    · cases u with
      | app _ x _ => exact noForm ⟨_, a, x⟩
    · exact FixedPredicate.still.app (FixedPredicate.still.app (varStill 0) s) fn g

theorem noTree : ¬ Surface (probe seed) := by
  rintro ⟨_, p, n⟩
  obtain ⟨_, _, rfl, _, _⟩ := Root.fromLam p
  cases n with
  | nf k => exact noWeak ⟨_, p, k⟩

theorem strict : Test P () (probe seed) ∧ ¬ WN (probe seed) ∧ ¬ Surface (probe seed) :=
  ⟨good, noWeak, noTree⟩

end FrontierResearch.HeadDelivery.Control
