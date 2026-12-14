import FrontierResearch.NormalLossFour

namespace FrontierResearch.NormalLoss
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalTelescope (dummy dummySort)
open SingleChange (SomeSort)
open TwoActual (Input Seed top Early)
open ClosedReturn (H identity Lost)
open Delay (advance)
open DependentDomain (fixed)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e p : S}
  {A X U E g b c a d m n z : Tm S} {σ : Nat → Tm S} {j k l : Nat}

def pending (e : S) (A E : Tm S) :=
  app (sh (lam A (dummy e E))) (var 0)

theorem pendingTyped (v : Input P e (A :: Z) E σ) :
    R P (A :: Z) (pending e A E) (sort e) := by
  cases v.tel with
  | cons _ _ a =>
    have h := Has.prod a ((valid v.typed).sorts v.rules.ax) (v.rules.rule _)
    exact ActualIdentity.applyLast a (.abs (dummySort v.rules v.typed) h)

theorem pendingAfter (v : Input P e (A :: Z) E σ) (p : PrefixSorted P A E σ) :
    SomeSort P [] ((pending e A E).sub σ) := by
  obtain ⟨X, U, _, _, l, g, x, z, _, a, c⟩ := extract v p
  have h := Has.prod x ((valid z).sorts v.rules.ax) (v.rules.rule _)
  have y := Has.abs (dummySort v.rules z) h
  rw [pending, sh, sub, sub_ren, sub, sub, dummy, NormalTelescope.arrSub]
  exact ⟨_, e, .app (.lam l (.pi .refl (g.ren _))) .refl, NormalTelescope.applyConv y a c⟩

theorem atThree (v : Input P e (A :: Z) E σ) (p : PrefixSorted P A E σ) :
    R P [] (advance 3 (top e (openQ e (A :: Z) (short e Z A E) σ))) (sort e) := by
  rw [advance, top, dev, fixed (shortSeed v p).norm, fixed (ClosedReturn.fixed v.rules).2.1,
    plug v (shortFormal v).1, shortPlug v, iterate v]
  cases v.tel with
  | cons _ n _ =>
    rw [expose n v.normal]
    exact (frame v (pendingTyped v)).mpr (pendingAfter v p)

theorem startTwo (v : Seed P e m) : Early P e 2 m := by
  intro k l
  have h : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases h with rfl|rfl|rfl
  · exact v.start 0 (Nat.le_refl _)
  · exact v.input.coreTyped.2
  · change R P [] (dev (dev (app (lam (H e) m) (identity e)))) (sort e)
    rw [dev, fixed v.norm, fixed (ClosedReturn.fixed v.rules).2.1]
    have d : ClosedReturn.Data P e (H e) m (identity e) := by
      obtain ⟨n, w, x, a⟩ := ClosedReturn.fixed v.rules
      exact ⟨x, .abs v.typed (.prod x ((valid v.typed).sorts v.rules.ax) (v.rules.rule _)),
        a, .lam n v.norm, w⟩
    exact d.twice.2

def Edge (P : Spec S) (e : S) (k : Nat) (m : Tm S) :=
  Early P e k m ∧ NF (advance (k+1) (top e m)) ∧ Lost P [] (advance (k+1) (top e m))

theorem edgeFour (v : Input P e (A :: Z) E σ) (p : PrefixSorted P A E σ)
    (l : Lost P [] (E.sub σ)) :
    ∃ m, Seed P e m ∧ Edge P e 3 m := by
  refine ⟨_, shortSeed v p, ?_, ?_, (shortLoss v p l).2⟩
  · intro k b
    by_cases j : k ≤ 2
    · exact startTwo (shortSeed v p) k j
    rw [show k = 3 by omega]
    exact atThree v p
  · rw [four v p]
    exact PrincipalSupply.questionNF (inputDummy v)

end FrontierResearch.NormalLoss
