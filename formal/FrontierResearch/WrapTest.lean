import FrontierResearch.WrapTable
import FrontierResearch.ComponentTest

namespace FrontierResearch.WrapTest
open Tm Regular Root Spines Alternating Interval RuleRoute SortPaths
  WrapTransfer WrapSort WrapTable ComponentTest FreshSpine

def H := pi o (var 0)
private theorem star : R poly [] o a := .ax ⟨rfl,rfl⟩
private theorem formed : R poly [] H o := newProduct.1
private theorem plain : BareResult.Bare H := .prod .sort .var
private theorem rule : poly.rule false false false := ⟨rfl,rfl⟩
private theorem rule2 : poly.rule true false false := ⟨rfl,rfl⟩

private theorem typeArg (I : Bounds poly) : Hi I [] H o := by
  refine I.bound ⟨Subject.sound formed, ⟨_,Subject.sound star⟩, ?_⟩
  intro Δ ρ w args V s
  cases s with
  | nil c =>
    refine changeH ?_ c
    intro _ r
    cases (plain.rename ρ).fixed r
    exact ⟨_,_,.refl,.refl,w.only formed⟩
  | cons c =>
    obtain ⟨_,u,v⟩ := c.join
    obtain ⟨_,_,rfl,_⟩ := v.pi_inv
    cases u.fromSort

/-- All hypotheses of Check can hold with a nonempty list. Even the
    one-argument result is a product and allows another argument. -/
theorem exampleTest {I : Bounds poly} (k : Tight I) :
    Quiet poly ∧ Path poly false false true ∧ FamilyRoute.Inert poly false ∧
    Path poly false false false ∧ R poly [] H o ∧ BareResult.Bare H ∧ NeutralImage.ToPi H ∧
    Spine poly (Hi I) [] H [H] H ∧
    Hi I [ret false H] (wrap false 0 H [H]) (ret false H) ∧
    Lo I [ret false H] (wrap false 0 H [H]) (ret false H) := by
  have d : Spine poly (Hi I) [] H [H] H :=
    .cons (.red .refl) (Subject.sound formed) (Subject.sound formed) (typeArg I) (.nil (.red .refl))
  have x := retSort formed ⟨rfl,rfl⟩ rule rule2
  have l : R poly [ret false H] (var 0) (ret false H) := .start x
  have u : Hi I [ret false H] (wrap false 0 H [H]) (ret false H) :=
    upper k (.wk formed x) (.wk formed x) plain ⟨rfl,rfl⟩ rule rule2 l (mapSpine k d (up x))
  refine ⟨fun _ _ t _ => polyBlocked.2 t, .dom .nil rule, fun t _ => polyBlocked.2 t,
    .nil, formed, plain, ⟨_,_,.refl⟩, d, u, ?_⟩
  refine (WrapGap.agree (xs := [H]) (t := false) k (.red .refl) ?_).mp u
  intro Δ ρ _ A h
  simp only [List.mem_singleton] at h
  subst A
  intro f X v c
  exact (FreshDomain.returned (t := false) k c).mp v

/-- The two new sorts stay separate in the system where the test runs.
    Merging them first would introduce an active odd return. -/
theorem diagonalFails :
    Quiet (WrapTable.add poly) ∧
    ¬ Quiet (Guard.extendBy poly (fun _ => False) (fun _ => True)) := by
  have g : Quiet poly := fun _ _ t _ => polyBlocked.2 t
  refine ⟨quiet g, ?_⟩
  let P := Guard.extendBy poly (fun _ => False) (fun _ => True)
  have w : P.rule none none none := trivial
  intro h
  exact h (Path.dom .nil w) (Reach.refl _ _) ⟨none,none,none,trivial,w⟩

/-- The test does not require the argument to stay neutral. In
    context A:★ this is the identity at the free domain A → A. -/
theorem lambdaArgument :
    R poly [o] (lam (var 0) (var 0)) (pi (var 0) (var 1)) ∧
    ¬ Stuck (lam (var 0) (var 0) : Tm Bool) ∧
    FreshSpine.Risk 0 (WrapGap.Return (S := Bool) false [pi (var 0) (var 1)]) ∧
    ∀ {I : Bounds poly} {m T}, Tight I →
      Conv T (WrapGap.Return false [pi (var 0) (var 1)]) →
      (Hi I [o] m T ↔ Lo I [o] m T) := by
  have v : R poly [o] (var 0) o := .start star
  exact ⟨.abs (.start v) (.prod v (.wk v v) rule),
    fun c => c .refl, .next .refl (.product .refl ⟨_,_,.refl⟩),
    fun k e => WrapGap.identityDomain k 0 e⟩

end FrontierResearch.WrapTest
