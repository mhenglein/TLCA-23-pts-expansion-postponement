import FrontierResearch.NormalLossEdge
import FrontierResearch.Functions

namespace FrontierResearch.NormalLoss
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalTelescope (Tel lifted tail closedRen anywhere)
open SingleChange (SomeSort)
open TwoActual (Input Seed)
open ClosedReturn (H identity)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e p q t : S}
  {A X T U E f g b c a d n z : Tm S} {σ τ : Nat → Tm S} {i j l : Nat}

open ContextStep (underOne)

def masked (A E f : Tm S) :=
  (underOne E).inst (app (app (sh f) (sh A)) (var 0))

theorem fastFormal (v : Input P e (A :: Z) E σ) (a : R P Z A (sort e)) :
    R P ((A :: Z) ++ [H e]) (masked A E (var Z.length)) (sort e) ∧
      NF (masked A E (var Z.length)) := by
  have w := Tel.nil.valid.extend v.h
  have d := SingleChange.concat (valid a) w
  have l : Lookup (Z ++ [H e]) Z.length (H e) :=
    SingleChange.beforeVars v.h (SingleChange.firstVar v.h []) Z
  have g := SingleChange.longer d a
  have j := Has.wk (d.vars l) g
  rw [closedRen v.h] at j
  have y := ClosedReturn.applyId j (Has.wk g g) (Has.start g)
  let b := app (app (sh (var Z.length)) (sh A)) (var 0)
  have t : MapTo P .only (A :: Z) ((A :: Z) ++ [H e])
      (fun i => Tm.single b (under Nat.succ i)) := by
    refine ⟨d.extend g, ?_⟩
    intro i T h
    have u (X : Tm S) : (sh X).sub (fun i => Tm.single b (under Nat.succ i)) = sh X := by
      rw [sh, sub_ren, ren_as_sub]
      rfl
    cases h with
    | zero => rw [u]; exact y
    | succ h => rw [u]; exact (d.extend g).vars (.succ (SingleChange.includeVars h _))
  cases v.tel with
  | cons _ n _ =>
    have q : NF b := .app (.app .var (n.ren _) (by intro _ _ eq; cases eq)) .var
      (by intro _ _ eq; cases eq)
    refine ⟨?_, (v.normal.ren _).inst q (by intro _ _ eq; cases eq)⟩
    rw [masked, underOne, inst, sub_ren]
    exact transport v.typed t

theorem maskedSub (A E f : Tm S) (σ : Nat → Tm S) :
    (masked A E f).sub σ =
      (E.sub (lift (tail σ))).inst (app (app (f.sub (tail σ)) (A.sub (tail σ))) (σ 0)) := by
  have q : (fun i => lift σ (under Nat.succ i)) = lift (tail σ) := by
    funext i
    cases i <;> rfl
  rw [masked, sub_inst, underOne, sub_ren, q, sub, sub, sub, sh, sh, sub_ren, sub_ren]
  rfl

theorem maskedJoined (v : Input P e (A :: Z) E σ) :
    (masked A E (var Z.length)).sub (joined (A :: Z) σ) =
      (E.sub (lift (tail σ))).inst (app (app (var 0) (A.sub (tail σ))) (σ 0)) := by
  have u := joinedBound (inputPrefix v).typed (tail σ)
  rw [sub, sub] at u
  rw [maskedSub, joinedTail, joinedZero, (Tm.pi.inj u).1, (Tm.pi.inj u).2, sub]
  simp [joined]

theorem maskedSorted (v : Input P e (A :: Z) E σ) (only : ∀ p : S, p = e)
    (p : PrefixSorted P A E σ) :
    SomeSort P [H e] ((masked A E (var Z.length)).sub (joined (A :: Z) σ)) := by
  obtain ⟨X, U, q, _, l, g, x, z, _, a, c⟩ := extract v p
  cases only q
  have w := Tel.nil.valid.extend v.h
  have y := ClosedReturn.atType (w.vars (SingleChange.firstVar v.h [])) (anywhere x w)
  have b := NormalTelescope.applyConv y (anywhere a w) c
  rw [inst_ren_succ] at b
  have u := instantiate (SingleChange.longer (SingleChange.concat (valid z) w) z) b
  rw [maskedJoined v]
  exact ⟨_, _, (g.sub _).trans (Root.arg U (.app (.app .refl l) .refl)), u⟩

theorem fastSeed (v : Input P e (A :: Z) E σ) (only : ∀ p : S, p = e)
    (p : PrefixSorted P A E σ) :
    Seed P e (openQ e (A :: Z) (masked A E (var Z.length)) σ) := by
  obtain ⟨q, a⟩ := domain (inputPrefix v).typed
  cases only q
  exact ready v (fastFormal v a).1 (fastFormal v a).2 (maskedSorted v only p)

theorem maskedPlug (v : Input P e (A :: Z) E σ) :
    (masked A E (var Z.length)).sub (lifted (A :: Z) (Tm.single (identity e))) =
      masked A E (identity e) := by
  let τ := Tm.single (identity e)
  have u := ActualIdentity.bound (inputPrefix v).typed τ
  rw [sub] at u
  have q : (fun i => lift (lift (lifted Z τ)) (under Nat.succ i)) =
      fun i => (lift (lifted Z τ) i).ren (under Nat.succ) := by
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [under, lift, ren_ren]
  unfold masked underOne
  rw [sub_inst, lifted, sub_ren, q, ← ren_sub, (Tm.pi.inj u).2,
    sub, sub, sub, sh, sh, sub_ren_succ, sub_ren_succ, sub,
    TwoActual.through Z τ (ClosedReturn.fixed v.rules).2.2.2 rfl, (Tm.pi.inj u).1]
  rfl

end FrontierResearch.NormalLoss
