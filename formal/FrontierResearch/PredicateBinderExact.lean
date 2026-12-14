import FrontierResearch.PredicateBinderBoundary

namespace FrontierResearch.PredicateBinder
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open NormalTelescope (Rules Tel anywhere dummySort)
open SingleChange (SomeSort)
open HeadCall (CanType)
open FixedPredicate (varStill variableAt)
universe u
variable {S : Type u} {P : Spec S} {e t : S} {L I f g b a d m n : Tm S} {j k l : Nat}
  {p₀ r h u : Tm S}

open FixedPredicate (Exact exactIf)

theorem PairData.backId (r : Rules P e) (v : PairData P e p₀ I L) (d : SomeSort P [] L) :
    CanType P [] ((once e (var 1) p₀).inst (actual e)) := by
  rw [plug r v.typed]
  have b := newSort r
  have g := Tel.nil.valid.extend b
  have k := Has.app (anywhere (mono r).2.2.1 g) (g.vars (SingleChange.firstVar b []))
  rw [inst_ren_succ] at k
  obtain ⟨_, _, l, u⟩ := d
  have t := ending r k v.typed (v.exposes.red.trans (.pi .refl (l.ren _))) u
  exact ⟨_, .abs t (.prod b (anywhere (dummySort r u) g) (r.rule _))⟩

theorem pointwise (r : Rules P e) (v : PairData P e p₀ I L) :
    Exact P [new e] (sample e (var 0) p₀) (SomeSort P [] L) ∧
    Exact P [] ((once e (var 1) p₀).inst (actual e)) (SomeSort P [] L) := by
  have x := newSort r
  have l := SingleChange.firstVar x []
  exact ⟨exactIf (v.read r (variableAt l) (varStill 0))
      (v.back r ((Tel.nil.valid.extend x).vars l)), exactIf (v.afterId r) (v.backId r)⟩

theorem sampleNormal (n : NF p₀) (e : S) :
    NF (sample e (var 0) p₀) ∧ NF (once e (var 1) p₀) := by
  have j {m : Tm S} (b : NF m) (h : NonLam m) : NF (sample e m p₀) := by
    have k : NF (call e m p₀) := .app (.app b n h) .sort (by intro _ _ h; cases h)
    exact .lam .sort (k.ren _)
  exact ⟨j .var (by intro _ _ h; cases h), .lam (normal e).2.2.2
    (j (.app .var .var (by intro _ _ h; cases h)) (by intro _ _ h; cases h))⟩

theorem sampleRed (k : Red p₀ m) (e : S) (f : Tm S) :
    Red (sample e f p₀) (sample e f m) :=
  .lam .refl ((Red.app (.app .refl k) .refl).ren _)

theorem sampleWeak (n : PrincipalSupply.WN p₀) (e : S) :
    PrincipalSupply.WN (sample e (var 0) p₀) ∧ PrincipalSupply.WN (once e (var 1) p₀) := by
  obtain ⟨_, k, a⟩ := n
  exact ⟨⟨_, sampleRed k _ _, (sampleNormal a e).1⟩,
    ⟨_, .lam .refl (sampleRed k _ _), (sampleNormal a e).2⟩⟩

end FrontierResearch.PredicateBinder
