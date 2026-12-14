import FrozenRepeat

namespace FrontierResearch.Frozen
open Tm Regular
open NormalTelescope (applyConv)
open Uniqueness (piParts)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {G Γ Δ Z : List (Tm S)} {s t : S} {A B X Y T U V W F : Tm S}
  {u v a b c f g h n r x y z m : Tm S} {σ τ : Nat → Tm S} {i j l : Nat}
open Uniqueness (view)
open ResidualCall (Source Site call reflMap)
variable {H : Source S} {d M N : Tm S} {ρ : Nat → Nat} {p q o : S}

open ReturnSite (input lhs rhs argument first second actual place)
open FreshApplied (Fresh)
variable {e : S} {L : Tm S}
open NormalTelescope (Rules dummy dummySort)
open ReturnSite (slot useId guardAt readAt)

open NormalTelescope (wrap)

def pack (e : S) (B : Tm S) := pi (sort e) (pi (var 0) B)
def source (e : S) := pack e (lhs e)
def target (e : S) := pack e (rhs e)
def call (L z : Tm S) := app (app (var 0) (sh L)) (sh z)
def bodyAt (e : S) (L z : Tm S) := wrap e (call (sh L) (sh z))

theorem packed (r : Rules P e) (v : Valid P .only Γ) (b : R P (input e) B (sort e)) :
    R P Γ (pack e B) (sort e) := by
  have t := v.sorts r.ax
  have a := Has.start t
  exact .prod t (.prod a (SingleChange.longer ((v.extend t).extend a) b) (r.rule _)) (r.rule _)

theorem packedSite (e : S) :
    Site (ReturnSite.mark e) (source e) (target e) := .cod (.cod (place e))

theorem result (l : R P Γ L (sort e)) (d : Red L U)
    (x : R P Γ z U) (t : R P Γ m (source e)) :
    R P Γ (app (app m L) z) (guardAt e L (useId L z)) := by
  have f : R P Γ (app m L) (pi L ((lhs e).sub (lift (single L)))) :=
    .app (B := pi (var 0) (lhs e)) t l
  have y := Has.app (.reduce rfl f (.pi d .refl)) x
  unfold inst lhs at y
  rw [ReturnSite.guardSub, ReturnSite.guardSub] at y
  change R P Γ _ (guardAt e ((sh L).inst z) (useId ((sh L).inst z) z)) at y
  rwa [inst_ren_succ] at y

theorem after (e : S) (L z : Tm S) :
    (bodyAt e L z).inst (var 0) = wrap e (call L z) := by
  unfold bodyAt call wrap sh inst
  simp only [sub, sub_ren_succ]
  change lam (sort e) (sh (app (app (var 0)
    ((sh (sh L)).inst (var 0))) ((sh (sh z)).inst (var 0)))) = _
  rw [inst_ren_succ, inst_ren_succ]

theorem before (r : Rules P e) (l : R P Γ L (sort e)) (d : Red L U)
    (x : R P Γ z U) :
    ∃ T, R P (target e :: Γ) (app (lam (source e) (bodyAt e L z)) (var 0)) T := by
  have y := packed r (valid l) (second r)
  have h := packed r ((valid l).extend y) (first r)
  have a := Has.wk (.wk l y) h
  have v := Has.wk (.wk x y) h
  have k := (d.ren Nat.succ).ren Nat.succ
  have f : R P (source e :: target e :: Γ) (var 0) (source e) := .start h
  have t := result a k v f
  have w := dummySort r (ReturnSite.guardSort r a (ReturnSite.idAt r a k v))
  have b := Has.abs (.wk t ((valid t).sorts r.ax)) w
  have u := Has.abs b (.prod h w (r.rule _))
  have j : R P (target e :: Γ) (var 0) (target e) := .start y
  exact ⟨_, .app (.reduce rfl u (.pi (packedSite e).event.one.red .refl)) j⟩

theorem extendWitness (r : Rules P e) (l : R P Γ L (sort e)) (d : Red L U)
    (x : R P Γ z U) (no : ∀ ⦃v T s⦄, Red z v → R P Γ v T → R P Γ T (sort s) → False) :
    Witness P e (target e :: Γ) := by
  have y := packed r (valid l) (second r)
  refine ⟨[], _, _, _, .wk l y, d.ren Nat.succ, .wk x y, ?_⟩
  intro u T s t b k
  have f := Has.abs (.wk b ((valid b).sorts r.ax)) (dummySort r k)
  have a : HeadCall.Recover P (target e :: Γ) (wrap e (sh z)) :=
    ⟨_, .lam .refl (t.ren Nat.succ), _, f⟩
  rw [← NormalTelescope.wrapRen] at a
  obtain ⟨_, _, _, q, j, w⟩ := ContextForce.sortedBody r.ax (ContextForce.drop (valid l) a)
  exact no q j w

end FrontierResearch.Frozen
