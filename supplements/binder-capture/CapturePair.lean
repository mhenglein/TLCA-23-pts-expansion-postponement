import CaptureShell

/-! Add a z-dependent domain to a direct comparison. Both answers
have the same added domain, including on the before side. -/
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

def barrier (e : S) (C : Tm S) := arr (observe e (after e)) C

def coupled (e : S) (A C a : Tm S) :=
  predicate e A (family e A (arr (observe e (var 1)) C)) a

theorem shape (r : Rules P e) (A C a : Tm S) :
    coupled e A C a =
      lam (base e) (shell e A A (sort e) ((C.ren Nat.succ).ren Nat.succ) a) := by
  have p : sh (observe e (var 1)) = observe e (var 2) := by
    rw [sh, ren_as_sub, observeSub r]; rfl
  unfold coupled predicate family dummy shell
  rw [arr, arr, ren, show (observe e (var 1)).ren Nat.succ = _ from p, ren_ren, ren_ren]
  rfl

theorem coupledSort (r : Rules P e) (x : R P [] A (sort e)) (c : R P [A] C (sort t))
    (y : R P [] a Y) (k : Conv Y A) : R P [] (coupled e A C a) (testTy e) := by
  have b := PredicateBinder.baseSort r
  have v := (valid b).extend b
  have g := Has.start b
  rw [closedRen b] at g
  have j := anywhere x v
  have u := Has.wk g j
  rw [closedRen b] at u
  have h := observeSort r u
  have l := SingleChange.longer (Γ := [A]) (Δ := [base e]) (v.extend j) c
  have f := PredicateBinder.familyTy r j (arrowSort r h l)
  exact PredicateBinder.abstract e _ (PredicateBinder.use g j f (anywhere y v) k) r

theorem keep (c : R P [A] C (sort t)) (z : Tm S) :
    C.sub (lift (Tm.single z)) = C := by
  rw [NormalTelescope.scope c _ var (by rintro (_ | j) k; rfl; cases Nat.lt_of_succ_lt_succ k), sub_id]

theorem reveal (r : Rules P e) (x : R P [] A (sort e)) (c : R P [A] C (sort t))
    (y : R P [] a Y) (b : R P [] z (base e)) :
    Head (app (coupled e A C a) z)
      (applyTo z A (family e A (arr (observe e z) C)) a) := by
  refine .cons .root ?_
  simp only [inst, PredicateBinder.applySub, sub, Tm.single, closed x, closed y,
    family, dummy, arrSub, observeSub r, lift, closedRen b, keep c]
  exact .nil

theorem finish (r : Rules P e) (A C a : Tm S) (b : R P [] z (base e)) :
    Head (app (family e A (arr (observe e z) C)) a)
      (dummy e (arr (observe e z) (C.inst a))) := by
  have w := PredicateBinder.headDummy e A (arr (observe e z) C) a
  rwa [inst, arrSub, closed (observeSort r b)] at w

theorem observeRed (e : S) :
    Red (observe e (before e)) (observe e (after e)) := by
  have v := PredicateBinder.step e
  have k := (v.red.ren Nat.succ)
  exact .pi .refl (Root.arg (core e) (.app .refl k))

theorem pair (r : Rules P e) (x : R P [] A (sort e)) (c : R P [A] C (sort t))
    (y : R P [] a Y) (k : Conv Y A) :
    PairData P e (coupled e A C a) (barrier e (C.inst (delay A a))) (barrier e (C.inst a)) := by
  have b := (both r).1
  have g := (both r).2
  have h := (reveal r x c y b).trans
    ((PredicateBinder.deferred _ _ _ _).trans (finish r _ _ _ b))
  exact ⟨coupledSort r x c y k, h.red.trans (.pi .refl ((Red.pi (observeRed e) .refl).ren Nat.succ)),
    ⟨_, arrowSort r (observeSort r g) (instantiate c (FixedPredicate.delayId r x y k))⟩,
    (reveal r x c y g).trans ((PredicateBinder.immediate _ _ _ _).trans (finish r _ _ _ g))⟩

end FrontierResearch.BinderCapture
