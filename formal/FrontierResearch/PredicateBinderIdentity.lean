import FrontierResearch.PredicateBinderCompare

namespace FrontierResearch.PredicateBinder
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalTelescope (Rules Tel dummy wrap closedRen closed anywhere dummySort)
open NormalReturn (arr)
open SingleChange (SomeSort arrow)
open HeadCall (Recover)
open ActualIdentity (ident)
open TwinStream (Head)
open FixedPredicate (Track still varStill variableAt openLam)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e t : S} {L U I f g b a d n z : Tm S}
  {j k l : Nat} {p₀ r y h u : Tm S}

def request (e : S) := arr (new e) (old e)
def target (e : S) := arr (new e) (new e)
def actual (e : S) := ident (new e)
def once (e : S) (f p₀ : Tm S) := lam (new e) (sample e (app f (var 0)) p₀)

theorem mono (r : Rules P e) :
    R P [] (request e) (sort e) ∧ R P [] (target e) (sort e) ∧
    R P [] (actual e) (target e) ∧ NF (target e) ∧ NF (actual e) := by
  have a := newSort r
  have b := (normal e).2.2.2
  exact ⟨arrow r a (oldSort r), arrow r a a, ActualIdentity.identity r a,
    .pi b (b.ren _), .lam b .var⟩

theorem onceStep (e : S) : Erasing.One (request e) (target e) :=
  .cod (one e)

theorem PairData.start (r : Rules P e) (v : PairData P e p₀ I L) :
    R P [old e] (sample e (var 0) p₀) (dummy e I) := by
  obtain ⟨_, d⟩ := v.sorted
  exact ending r ((Tel.nil.valid.extend (oldSort r)).vars
    (SingleChange.firstVar (oldSort r) [])) v.typed v.initial d

theorem PairData.oldOnce (r : Rules P e) (v : PairData P e p₀ I L) :
    R P [request e] (once e (var 1) p₀) (arr (new e) (dummy e I)) := by
  obtain ⟨_, d⟩ := v.sorted
  have x := newSort r
  have a := (mono r).1
  have g := Tel.nil.valid.extend a
  have b := g.extend (anywhere x g)
  have z := Has.app (b.vars (FixedPredicate.secondVar a _))
    (b.vars (SingleChange.firstVar x _))
  rw [inst_ren_succ] at z
  have y := ending r z v.typed v.initial d
  have j := dummySort r d
  have k := anywhere (arrow r x j) g
  unfold arr at k ⊢
  rw [closedRen j] at k ⊢
  exact .abs y k

theorem plug (r : Rules P e) (u : R P [] p₀ (testTy e)) :
    (once e (var 1) p₀).inst (actual e) = once e (actual e) p₀ := by
  simp only [once, sample, wrap, call, inst, sub, sh, sub_ren_succ,
    closed (newSort r), closed u]
  rfl

theorem PairData.afterId (r : Rules P e) (v : PairData P e p₀ I L)
    (h : Recover P [] ((once e (var 1) p₀).inst (actual e))) : SomeSort P [] L := by
  rw [plug r v.typed] at h
  have k := Track.call (P := P) (Γ := [new e]) (FixedPredicate.trackId (new e))
    (a := var 0) .nil
  rw [inst_ren_succ] at k
  have t : Track P [new e] (app (actual e) (var 0)) (new e) := by
    intro n U l d
    exact k (variableAt (SingleChange.firstVar (newSort r) [])) l d
  have a : Head (app (actual e) (var 0)) (var 0) := .cons .root .nil
  exact v.read r t (still.ofHead a (varStill _)) (openLam (newSort r) h)

end FrontierResearch.PredicateBinder
