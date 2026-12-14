import NeutralExtend
import FrontierResearch.NormalLossFinal

/-! Application to specialization over a nonnormalizing target context. -/
namespace FrontierResearch.NeutralReflect
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

open PrincipalSupply (Weak WN Spine)
open NormalTelescope (Rules Tel Supply ClosedSpecializes Blocks feed prod skip tail
  dummy dummySort closed closedRen closeProd anywhere)
open NormalReturn (arr)
open ContextStep (sh)
open VisibleArgument (AtHead)
open SingleChange (SomeSort)
open TwinStream (Head)
variable {e : S} {Z : List (Tm S)}

theorem Generated.before (g : Generated P Γ T) (l : Red U T) : Generated P Γ U := by
  obtain ⟨_, _, _, _, n, d, z, x, u⟩ := g
  exact ⟨_, _, _, _, n, d, z, x, (l.ren _).trans u⟩

theorem feedSpine (v : MapTo P .ordinary Z Γ σ) (n : ∀ i, i < Z.length → NF (σ i))
    (w : Spine P Γ f ((prod Z T).sub (skip Z σ))) :
    Spine P Γ (feed Z σ f) (T.sub σ) := by
  induction Z generalizing T σ with
  | nil => exact w
  | cons A Z ih =>
    have p := ih (T := pi A T) (σ := tail σ) (Regular.tail v)
      (fun i l => n _ (Nat.succ_lt_succ l)) w
    have y := v.vars .zero
    rw [sub_ren] at y
    rw [sub] at p
    have u := Spine.next p .nil (n 0 (Nat.zero_lt_succ _)) y
    rw [NormalTelescope.finish] at u
    exact u

theorem first (Z : List (Tm S)) (σ : Nat → Tm S) :
    AtHead 0 (feed Z σ (var 0)) := by
  induction Z generalizing σ with
  | nil => exact .var
  | cons _ _ ih => exact .app (ih _)

/-- The instance need not be R-sorted and its sort need not be e.
A final dummy input makes it possible to close the preceding telescope. -/
theorem instanceGenerated (r : Rules P e) (z : Tel P Z) (x : R P Z T (sort s))
    (n : NF T) (d : Supply P Z Γ σ) : Generated P Γ (T.sub σ) := by
  have y := closeProd r z (dummySort r x)
  have a := anywhere y d.valid
  have v := d.up a
  have l : Lookup (prod Z (dummy e T) :: Γ) 0
      ((prod Z (dummy e T)).sub (skip Z (fun i => sh (σ i)))) := by
    rw [closed y]
    have b := Lookup.zero (A := prod Z (dummy e T)) (Ξ := Γ)
    rwa [closedRen y] at b
  have p := feedSpine (T := dummy e T) (v.ordinary z) v.nf (.start l)
  rw [dummy, arr, sub, sub_ren_succ, ← ren_sub] at p
  have k := Spine.next p .nil (a := sort e) .sort ((valid a).extend a |>.sorts r.ax |> Subject.sound)
  rw [inst_ren_succ] at k
  exact ⟨_, _, _, _, z.normalProd (.pi .sort (n.ren _)), Subject.sound a,
    .app (first ..), k, by rw [ren_sub]; exact .refl⟩

theorem Generated.sort (r : Rules P e) (test : ClosedSpecializes P e)
    (c : Covered P Γ) (u : Generated P Γ T) : SomeSort P Γ T := by
  obtain ⟨Y, _, _, _, n, d, _, h, l⟩ := u
  have x := (c.answer r test n d).sort
  have w := c.add r test x (generatedWN x ⟨_, .refl, n⟩)
  obtain ⟨_, _, _, p, b, k⟩ := w.through r test h
  obtain ⟨_, i, q⟩ := NormalTelescope.strip (valid x) (l.trans b) k
  exact ⟨_, p, i, q⟩

theorem Covered.specializes (r : Rules P e) (test : ClosedSpecializes P e)
    (c : Covered P Γ) (z : Tel P Z) (x : R P Z T (sort s))
    (n : NF T) (d : Supply P Z Γ σ) : SomeSort P Γ (T.sub σ) :=
  (instanceGenerated r z x n d).sort r test c

/-- Following a first product preserves generation. If the fresh call
already returned a reduct, use its first product. Factorization puts the
new result below the original first return. -/
theorem Generated.follow (g : Generated P Γ T) (j : Head T (pi A B))
    (n : NF a) (y : D P Γ a A) (x : D P Γ T (Tm.sort s)) :
    Generated P Γ (B.inst a) := by
  obtain ⟨Y, _, f, U, ny, d, z, w, l⟩ := g
  have k := j.ren Nat.succ
  obtain ⟨_, p, q⟩ := ((Conv.red l).symm.trans (.red k.red)).join
  obtain ⟨_, _, rfl, _, _⟩ := q.pi_inv
  obtain ⟨D, E, r⟩ := HeadFrame.readyOf (WeakHead.standard p)
  obtain ⟨_, _, eq, m, t⟩ := (k.factor (l.trans r.red)).pi_inv
  cases eq
  obtain ⟨_, u⟩ := domain (Subject.reduction (.wk x d) (l.trans r.red))
  have b := Has.conv rfl (.wk y d) u (.red m)
  refine ⟨_, _, _, _, ny, d, .app z, .next w r (n.ren _) b, ?_⟩
  rw [ren_inst]
  exact t.sub _

/-- Every C089 test whose target admits these successive
representations has the claimed R answer. No length bound is needed. -/
theorem fixedSeven (r : Rules P e) (test : ClosedSpecializes P e)
    (z : Tel P Z) (d : Blocks P Z (V :: T :: Γ) σ) (w : Built P (V :: T :: Γ))
    (x : R P Z (NormalTelescope.seven e) (sort e)) :
    R P (V :: T :: Γ) (NormalTelescope.seven e) (sort e) := by
  have h := transport (Subject.sound x) (d.supply.ordinary z)
  rw [NormalTelescope.sevenFixed d] at h
  exact ((w.covered r test).answer r test (NormalTelescope.sevenNF e) h).sort

theorem fixedFive (r : Rules P e) (test : ClosedSpecializes P e)
    (z : Tel P Z) (d : Blocks P Z (T :: Γ) σ) (w : Built P (T :: Γ))
    (x : HeadCall.CanType P Z (SortArgument.five e)) :
    HeadCall.CanType P (T :: Γ) (SortArgument.five e) := by
  obtain ⟨_, u⟩ := x
  have h := transport (Subject.sound u) (d.supply.ordinary z)
  rw [NormalTelescope.fiveFixed d] at h
  have n : NF (SortArgument.five e) := .lam .sort (.app .var .sort (by intro _ _ k; cases k))
  obtain ⟨_, b, _⟩ := ((w.covered r test).answer r test n h).matched
  exact ⟨_, b⟩

end FrontierResearch.NeutralReflect
