import FrontierResearch.FreshDomain
import FrontierResearch.ComponentTest

namespace FrontierResearch.FreshTest
open Tm Regular Spines Alternating Interval NeutralImage FreshSpine ComponentTest

def H := pi o (var 0)
private theorem star : R poly [] o a := .ax ⟨rfl,rfl⟩
private theorem hSort : R poly [] H o := newProduct.1

/-- A declared variable is in the lower class even at a risky type. -/
private theorem declared {I : Bounds poly} (k : Tight I) {A : Tm Bool} (g : R poly [] A o) :
    I.lo ⟨[A],var 0,A.ren Nat.succ⟩ := by
  have h : R poly [A] (var 0) (A.ren Nat.succ) := .start g
  refine k.exactly.1 ⟨Subject.sound h, ⟨_, Subject.sound (.wk g g)⟩, ?_⟩
  intro Δ ρ w
  apply fromEmpty w.valid k.exactly.2 (variableStuck (ρ 0))
  intro V r
  cases variableOnly r
  exact ⟨_, _, .refl, .refl, w.only h⟩

private theorem hUpper (I : Bounds poly) : I.hi ⟨[H],H,o⟩ := by
  have d : R poly [H] H o := .wk hSort hSort
  refine I.bound ⟨Subject.sound d, ⟨_, Subject.sound (.wk star hSort)⟩, ?_⟩
  intro Δ ρ w args V path
  cases path with
  | nil c =>
    refine changeH ?_ c
    intro V r
    obtain ⟨_, _, rfl, l, p⟩ := Red.pi_inv (A := o) (B := var 0) r
    rw [l.fromSort, variableOnly p]
    exact ⟨_, _, .refl, .refl, w.only d⟩
  | cons c =>
    obtain ⟨_, v, b⟩ := c.join
    obtain ⟨_, _, rfl, _⟩ := b.pi_inv
    cases Red.fromSort (s := false) v

/-- In λ2 a type argument H opens another slot even though h : H
    passes the upper test. The argument list uses actual upper members. -/
theorem longer {I : Bounds poly} (k : Tight I) :
    I.hi ⟨[H],var 0,H⟩ ∧ I.lo ⟨[H],var 0,H⟩ ∧
    ¬ ToPi (var 0 : Tm Bool) ∧ SafeMap (single H) ∧ ToPi ((var 0).inst H) ∧
    Spine poly (usePool I.hi) [H] H [H,H] H ∧
    R poly [H] (app (app (var 0) H) H) H := by
  have hi : I.hi ⟨[H],var 0,H⟩ := I.sub (declared k hSort)
  have h : R poly [H] H o := .wk hSort hSort
  have f : R poly [H] (app (var 0) H) H := .app (B := var 0) (.start hSort) h
  have step := Subject.sound h
  have x := hUpper I
  refine ⟨hi, (FreshDomain.returned k (t := false) (.red .refl)).mp hi, variableNotPi 0,
    ?_, ⟨o,var 0,.refl⟩, .cons (.red .refl) step step x
      (.cons (.red .refl) step step x (.nil (.red .refl))), .app (B := var 0) f h⟩
  rintro (_ | i)
  · intro X b p
    obtain ⟨_, _, eq, _⟩ := Red.pi_inv (A := o) (B := var 0) p
    cases eq
  · exact variableStuck i

def family := pi o (pi (var 0) (var 1))
def ident := lam o (lam (var 0) (var 0))
def arrow := pi H H
def identH := lam H (var 0)

private theorem arr : R poly [] arrow o := .prod hSort (.wk hSort hSort) ⟨rfl,rfl⟩
private theorem arg : R poly [] identH arrow := .abs (.start hSort) arr

/-- The first slot supplies a product. The next domain is exactly
    the preceding binder. Its argument can now return a lambda. -/
theorem dependent :
    R poly [] ident family ∧ Risk 0 family ∧ R poly [] (app (app ident arrow) identH) arrow ∧
    Red (app (app ident arrow) identH) identH := by
  have x : R poly [o] (var 0) o := .start star
  have p : R poly [o] (pi (var 0) (var 1)) o := .prod x (.wk x x) ⟨rfl,rfl⟩
  have d : R poly [] ident family := .abs (.abs (.start x) p) (.prod star p ⟨rfl,rfl⟩)
  have f : R poly [] (app ident arrow) (pi arrow arrow) :=
    .app (B := pi (var 0) (var 1)) d arr
  have r : Red (app ident arrow) (lam arrow (var 0)) := .beta
  exact ⟨d, .next .refl (.bound .refl .refl (Nat.zero_lt_succ _)),
    .app (B := arrow) f arg, .trans (.app r .refl) .beta⟩

/-- Removing the restriction on images loses both head reflection
    and commutation with a single complete development. -/
theorem newRedex :
    MapTo poly .ordinary [arrow,H] [H] (single identH) ∧
    R poly [arrow,H] (app (var 0) (var 1)) H ∧
    ¬ SafeMap (single identH) ∧ Stuck (var 0 : Tm Bool) ∧
    ¬ Stuck ((var 0).inst identH) ∧
    dev ((app (var 0) (var 1)).inst identH) ≠ (dev (app (var 0) (var 1))).inst (dev identH) := by
  have a : R poly [H] arrow o := .wk arr hSort
  have j : R poly [H] identH arrow := .wk arg hSort
  have t : R poly [arrow,H] (app (var 0) (var 1)) H :=
    .app (B := H) (.start a) (.wk (.start hSort) a)
  refine ⟨Barrier.one (Subject.sound j), t, fun k => k 0 (A := H) (b := var 0) .refl,
    variableStuck 0, fun k => k (A := H) (b := var 0) .refl, ?_⟩
  intro e
  cases e

/-- A product domain witnesses the condition even for a lower member. -/
theorem productDomain {I : Bounds poly} (k : Tight I) :
    Risk 0 (pi arrow arrow) ∧ I.lo ⟨[pi arrow arrow],var 0,pi arrow arrow⟩ :=
  ⟨.product .refl ⟨_, _, .refl⟩, declared k (.prod arr (.wk arr arr) ⟨rfl,rfl⟩)⟩

theorem indices :
    ¬ Risk 0 (pi o (pi (var 1) (var 1))) ∧
    Risk 0 (pi o (pi (var 0) (var 1))) := by
  refine ⟨FreshDomain.skip ?_ (fun _ _ => Nat.zero_le _)
    (FreshDomain.skip (variableNotPi 1) ?_ (FreshDomain.stop (variableNotPi 1))), dependent.2.1⟩
  · rintro ⟨_, _, r⟩
    cases r.fromSort
  · intro i r
    cases variableOnly r
    exact Nat.le_refl _

end FrontierResearch.FreshTest
