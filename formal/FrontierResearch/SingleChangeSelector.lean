import FrontierResearch.SingleChangeChecker

namespace FrontierResearch.SingleChange
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p s t : S}
  {a b f g m n A B C L E : Tm S}
  {σ : Nat → Tm S} {i j r : Nat}
  {k l : Nat → Bool} {V d c : Tm S}
open NormalTelescope (Tel Supply Rules)
open NormalTelescope (prod feed dummy)
variable {h : Nat}
open NormalTelescope (ClosedSpecializes)
open ClosedReturn (Lost)
variable {n : Nat} {W : Tm S}
open NormalTelescope (closedRen anywhere)
open TwinStream (Head)
open NormalTelescope (closed closeProd abs feedSub feedRen)
variable {I J : Tm S}
open NormalTelescope (closeAbs beta)

/-- The same domain works for any e-sorted return on this telescope.
    In named notation, ΠZ. Πp:(ΠZ.e). p Z. -/
def selector (e : S) (Z : List (Tm S)) :=
  prod Z (pi (prod Z (sort e)) (ClosedReturn.run Z var))

def selectBody (Z : List (Tm S)) (σ : Nat → Tm S) (E : Tm S) :=
  app (ClosedReturn.run Z σ) (sh (abs Z E))

theorem selection (r : Rules P e) (z : Tel P Z) (d : Supply P Z [] σ)
    (x : R P Z E (sort e)) (n : NF E) (k : Red (feed Z σ (abs Z E)) V) :
    R P [] (selector e Z) (sort e) ∧
    NF (lam (selector e Z) (selectBody Z σ E)) ∧
    R P [selector e Z] (selectBody Z σ E) (sh V) := by
  let C := prod Z (sort e)
  let A := pi C (ClosedReturn.run Z var)
  have u := z.valid.sorts r.ax
  have c := closeProd r z u
  have y := anywhere c z.valid
  have q := closeAbs r z x u
  have av : Supply P Z Z var := by simpa using variables z.valid Tel.nil.valid
  have g := Has.start y
  rw [closedRen c] at g
  have m := (av.up y).use c g
  have a : R P Z A (sort e) := .prod y m (r.rule _)
  have j := closeProd r z a
  have nq := z.normalAbs n
  have na : NF A := .pi (z.normalProd .sort) ((av.up y).neutral 0).1
  have v := Has.start j
  rw [closedRen j] at v
  have b := (d.up j).use j v
  unfold A C at b
  rw [sub, closed c] at b
  have t := Has.app b (anywhere q (valid v))
  have f : (ClosedReturn.run Z var).sub (lift (fun i => sh (σ i))) =
      ClosedReturn.run Z (fun i => sh (σ i)) := by
    unfold ClosedReturn.run
    rw [feedSub]
    rfl
  rw [f, ClosedReturn.runInst] at t
  refine ⟨j, .lam (z.normalProd na) (.app ((d.up j).neutral 0).1 (nq.ren _)
    ((d.up j).neutral 0).2), ?_⟩
  unfold selectBody sh
  rw [closedRen q]
  have h := k.ren Nat.succ
  rw [feedRen, closedRen q] at h
  exact .reduce rfl t h


def Realizes (P : Spec S) (e : S) (V : Tm S) :=
  ∃ Z E σ, Tel P Z ∧ Supply P Z [] σ ∧ R P Z E (sort e) ∧ NF E ∧
    Red (feed Z σ (abs Z E)) V

theorem represents (r : Rules P e) (t : ClosedSpecializes P e)
    (v : R P [] V (sort e)) : Realizes P e V := by
  obtain ⟨Z, E, σ, z, x, n, d, p⟩ := NormalTelescope.factor r t v
  have b := beta Z σ E
  rw [closed (closeAbs r z x (z.valid.sorts r.ax))] at b
  exact ⟨Z, E, σ, z, d, x, n, b.trans p⟩

/-- A single closed change. Both sides have exactly the same normal
    domain. The lambda has its new type by introduction. -/
def Trial (P : Spec S) (e : S) :=
  ∃ Γ L I W Z E σ J,
    L = selector e Z ∧ Tel P Z ∧ Supply P Z [] σ ∧ R P Z E (sort e) ∧ NF E ∧
    Red (feed Z σ (abs Z E)) (prod Γ W) ∧
    NF (lam L (selectBody Z σ E)) ∧ R P [] L (sort e) ∧
    R P [L] (selectBody Z σ E) (sh (prod Γ W)) ∧
    R P [] (lam L (selectBody Z σ E)) (decl Γ L W) ∧
    R P Γ I (sort e) ∧ R P Γ W (sort e) ∧ Red I J ∧ Head W (dummy e J) ∧
    Lost P Γ J ∧ Change P [] (decl Γ L (dummy e I)) (decl Γ L W) (probe e Γ L I)

theorem trial (r : Rules P e) (x : R P Γ I (sort e)) (w : R P Γ W (sort e))
    (p : Red I J) (h : Head W (dummy e J)) (b : Lost P Γ J)
    (s : Realizes P e (prod Γ W)) : Trial P e := by
  obtain ⟨Z, E, σ, z, d, u, n, k⟩ := s
  obtain ⟨l, nf, y⟩ := selection r z d u n k
  have q := arrow r l (packClosed r w)
  refine ⟨_, _, _, _, Z, E, σ, _, rfl, z, d, u, n, k, nf, l, y, .abs y q, x, w, p, h,
    b, ⟨_, oldProbe r l x⟩, ⟨_, q⟩, ?_, ?_⟩
  · have f : Red (prod Γ (dummy e I)) (prod Γ (dummy e J)) :=
      packRed Γ (.pi .refl (p.ren _))
    exact (Conv.red (.pi .refl (f.ren _))).trans
      (.symm (.red (.pi .refl ((packRed Γ h.red).ren _))))
  · intro B g t a
    obtain ⟨_, _, m, j⟩ := readProbe r l x w p h ⟨_, _, g, a⟩
    exact b m _ j

theorem Trial.notEP (h : Trial P e) : ¬ EP P := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, d⟩ := h
  exact d.notEP

end FrontierResearch.SingleChange
