import ProbeData

namespace FrontierResearch.IdentityProbe
open Tm Regular Root Spines Alternating IdentityEdge
open FirstGap (Upper Lower)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H body)
open ContextStep (sh)
open PredicateUse (count uses)
open HeadCall (Recover)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {Γ Δ : List (Tm S)}
  {X Y A B T U f d k i m n a b c g h : Tm S}

theorem unused (m : Tm S) : count 0 (sh m) = 0 := by
  apply PredicateUse.distinct (ρ := id) (ψ := fun i => if i = 0 then 1 else i)
  · decide
  unfold sh
  rw [ren_ren, ren_ren]
  rfl

theorem once (e : S) (T f d : Tm S) : uses (bridge e T f d) = 1 := by
  change count 0 (body e T f d) = 1
  unfold body
  rw [count, count, count, unused, unused, unused]
  rfl

theorem bodyStep (p : Red T X) (q : Red f g) (z : Red d h) :
    Red (body e T f d) (body e X g h) :=
  .app (.app (.app .refl ((Red.pi p (Red.refl (t := sort e))).ren Nat.succ))
    (q.ren Nat.succ)) (z.ren Nat.succ)

theorem bodyParts (x : Red (body e T f d) m) :
    ∃ X g h, Red T X ∧ Red f g ∧ Red d h ∧ m = body e X g h := by
  have t := UpperCall.peel (args := [pi T (sort e), f, d]) (ρ := Nat.succ)
    (UpperCall.varStuck 0) x
  obtain ⟨_, _, a, r, rfl⟩ := t
  cases NF.var.frozen a
  cases r with
  | cons v k =>
    obtain ⟨_, _, rfl, p, y⟩ := v.pi_inv
    cases y.fromSort
    cases k with
    | cons q j =>
      cases j with
      | cons z n =>
        cases n
        exact ⟨_, _, _, p, q, z, rfl⟩

theorem parts (r : Rules P e) (x : Red (bridge e T f d) m) :
    ∃ X g h, Red T X ∧ Red f g ∧ Red d h ∧ m = bridge e X g h := by
  obtain ⟨_, _, rfl, u, v⟩ := fromLam x
  cases (ClosedReturn.fixed r).1.frozen u
  obtain ⟨_, _, _, p, q, z, rfl⟩ := bodyParts v
  exact ⟨_, _, _, p, q, z, rfl⟩

theorem everyReduct (r : Rules P e) (x : Red (bridge e T f d) m) : uses m = 1 := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := parts r x
  exact once _ _ _ _

end FrontierResearch.IdentityProbe
