import WorldBinder

namespace FrontierResearch.ClosedWorld
open Tm Regular Root
open Spines (Spine feed convRen renId changeH expandH feedRed Stuck neutralStep)
open Alternating (Node Pool Incl usePool)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
open UpperCall (Moves)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {M J : Pool S}
  {Γ Δ Ξ Z : List (Tm S)} {ρ τ : Nat → Nat} {j : Nat}
  {X Y A B T U f d k i m n b : Tm S} {xs : List (Tm S)}

open NormalTelescope (prod lifted scope closedRen)

def K (e : S) := pi (H e) (sort e)

def inside (Γ : List (Tm S)) (k : Tm S) := prod Γ (app k (var Γ.length))

def wrap (e : S) (Γ : List (Tm S)) (k : Tm S) := lam (H e) (inside Γ k)

theorem goodH (r : Rules P e) : Good P Γ (H e) := by
  intro Δ ρ w X d
  have a := ClosedReturn.fixed r
  change Red (H e) X at d
  cases a.1.frozen d
  exact ⟨_, _, .refl, anywhere a.2.2.1 w.world.valid⟩

theorem atK (r : Rules P e) (v : Valid P .only Γ) : R P Γ (K e) (sort e) := by
  have a := anywhere (ClosedReturn.fixed r).2.2.1 v
  exact .prod a (.wk (v.sorts r.ax) a) (r.rule _)

theorem liftAt (Γ : List (Tm S)) (σ : Nat → Tm S) :
    lifted Γ σ Γ.length = (σ 0).ren (fun i => i + Γ.length) := by
  induction Γ with
  | nil => exact (renId _).symm
  | cons A Γ ih =>
    rw [List.length_cons, lifted, lift, ih, ren_ren]
    rfl

theorem plugInside (v : World P Γ) (a : D P Γ k (K e)) (σ : Nat → Tm S) :
    (inside Γ k).sub σ = prod Γ (app k ((σ 0).ren (fun i => i + Γ.length))) := by
  have eq : k.sub (lifted Γ σ) = k :=
    (scope a _ var (fun _ h => ActualIdentity.keep _ _ h)).trans (sub_id k)
  rw [inside, ActualIdentity.prodSub v.valid, sub, eq, sub, liftAt]

theorem specialize (v : World P Γ) (a : D P Γ k (K e)) (ρ : Nat → Nat) (i : Tm S) :
    ((inside Γ k).ren (under ρ)).inst i =
    prod Γ (app k (i.ren (fun j => j + Γ.length))) := by
  rw [inst, sub_ren, plugInside v a]
  rfl

theorem openSeal (r : Rules P e) (v : World P Γ) (a : D P Γ k (K e)) :
    Red (app (wrap e Γ k) (identity e)) (prod Γ (app k (identity e))) := by
  refine .trans .beta ?_
  rw [inst, plugInside v a]
  change Red (prod Γ (app k ((identity e).ren _))) _
  rw [closedRen (ClosedReturn.fixed r).2.2.2]
  exact .refl

theorem typeInside (r : Rules P e) (v : World P Γ) (a : D P Γ k (K e)) :
    D P [H e] (inside Γ k) (sort e) := by
  have h := (ClosedReturn.fixed r).2.2.1
  have u := (goodH r).extend (empty P) h
  have f := (left v u).ordinary a
  rw [renId, renId] at f
  have i : D P [H e] (var 0) (H e) := .start (Subject.sound h)
  have y : D P (Γ ++ [H e]) (var Γ.length) (H e) := by
    have z := (right v u).ordinary i
    rw [closedRen h] at z
    simpa only [ren, Nat.zero_add] using z
  exact build r v.valid u.valid (.app (B := sort e) f y)

/-- Transport the two inputs from opposite sides of the same context.
    The old function sees a narrowing. The new argument sees weakening. -/
theorem inner (u : World P Δ)
    (a : Upper P Γ k (K e)) (x : Lower P Δ i (H e))
    (p : Moves Γ Ξ) (w : World P Ξ) :
    Handles P (Ξ ++ Δ) (app k (i.ren (fun j => j + Γ.length))) (sort e) := by
  have h : Map P Γ (Ξ ++ Δ) id := (shrink p w).thenMap (left w u)
  have f := a.safe h
  rw [renId, renId] at f
  rw [length p]
  have y := lowerMove x (right w u)
  have d := (openLow P y).typed
  obtain ⟨s, t⟩ := a.sorted
  have b := h.ordinary t
  rw [renId] at b
  intro V q
  exact f (.cons (.red .refl) b d y (.nil (.red .refl))) (endSort P _ e) q

theorem wrapUpper (r : Rules P e) (v : World P Γ) (a : Upper P Γ k (K e)) :
    Upper P [] (wrap e Γ k) (K e) := by
  refine bindUpper r (Subject.sound (ClosedReturn.fixed r).2.2.1)
    (typeInside r v a.typed) (goodH r) ?_
  intro Δ ρ i w x
  rw [specialize v a.typed]
  exact restoreProd r v w.world (fun _ p y => inner w.world a x p y)

/-- All terms in this test are closed. A recovered assignment can be
    unrelated to e. The test still runs after every reduction. -/
def Accepts (P : Spec S) (e : S) :=
  ∀ ⦃k⦄, Upper P [] k (K e) → Alive P [] (app k (identity e))

theorem acceptsOfEP (r : Rules P e) (ep : EP P) : Accepts P e := by
  intro k a
  exact aliveOfHandles (handlesOfEP ep
    (.app (B := sort e) a.typed (Subject.sound (ClosedReturn.fixed r).2.2.2)))

theorem acceptsOpen (r : Rules P e) (ok : Accepts P e)
    (v : World P Γ) (a : Upper P Γ k (K e)) : Alive P Γ (app k (identity e)) := by
  apply descend v.valid
  intro V q
  exact ok (wrapUpper r v a) ((openSeal r v a.typed).trans q)

end FrontierResearch.ClosedWorld
