import FrontierResearch.PredicateHeadFinal

namespace FrontierResearch.PredicateHead
open Tm Regular
open NormalTelescope (system)
open NormalReturn (arr)
open SingleChange (SomeSort)
open ExtraArgument.Fixed (NF)
open PredicateBinder (before delay testTy)
open Erasing (One)
open ActualIdentity (ident)
universe u
variable {S : Type u} {P : Spec S} {e s t : S} {C X Y V W I G : Tm S}
  {u a b d h m n w x y : Tm S} {i j k lo : Nat}

/-- No premise about a failed request. The entire subexpression
    may retain a fixed normal assignment through all reductions. -/
def ShiftTest (P : Spec S) (e : S) :=
  ∀ {X V Y C}, NF Y → R P [] Y (sort e) → R P [X] C (sort e) →
    ActualIdentity.Cut X V →
    (∃ i, ActualIdentity.Route (fun a => R P [] a (sort e)) i V (arr Y Y)) →
    (∀ {m}, Red (delay X (ident Y)) m → R P [] m (arr Y Y)) →
    One (C.inst (delay X (ident Y))) (C.inst (delay V (ident Y))) →
    R P [] (C.inst (delay X (ident Y))) (sort e) →
    SomeSort P [] (C.inst (delay V (ident Y)))

/-- Only the delayed operator is needed. No assumption on the
    immediate computation at the other operator. -/
def BeforeTest (P : Spec S) (e : S) :=
  ∀ {X V Y C}, NF Y → R P [] Y (sort e) → R P [X] C (sort e) →
    ActualIdentity.Cut X V →
    (∃ i, ActualIdentity.Route (fun a => R P [] a (sort e)) i V (arr Y Y)) →
    (∀ {W}, Red X W → R P [] (trial e X Y C W) (testTy e)) →
    Delayed P e (trial e X Y C X) → Delayed P e (trial e X Y C V)

theorem shiftTest (h : EP P) : ShiftTest P e := by
  intro X V Y C _ _ _ _ _ _ k y
  have d := Subject.reduction (Subject.sound y) k.red
  exact ⟨_, _, .refl, Repair.exactSort (Repair.drop (h _ _ _ d))⟩

theorem propagate (ep : EP P) (u : Red m n) (h : Delayed P e m) :
    Delayed P e n := by
  obtain ⟨_, x, _, y⟩ := h
  obtain ⟨_, s, t⟩ := Conv.join ((Conv.red x).symm.trans (.red (.app u (Red.refl (t := before e)))))
  obtain ⟨_, _, rfl, w, d⟩ := s.pi_inv
  cases w.fromSort
  obtain ⟨_, j, rfl⟩ := UpperCall.pull d
  exact ⟨_, t, _, Repair.exactSort (Repair.drop (ep _ _ _ (Subject.reduction (Subject.sound y) j)))⟩

theorem beforeTest (h : EP P) : BeforeTest P e := by
  intro X V Y C _ _ _ k _ _ t
  exact propagate h (.lam .refl (.app (.app (.app .refl k.one.red) .refl) .refl)) t

theorem Exact.fails (k : Exact P e lo) : ¬ (ShiftTest P e ∨ BeforeTest P e) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, d⟩ := k
  have h := d.crossing
  rintro (s | b)
  · exact TwoActual.noSort.mp (d.shiftedLoss .refl)
      (s h.normal h.domain h.body h.step h.rest d.uniform d.step d.sorted)
  exact d.threshold .refl
    (b h.normal h.domain h.body h.step h.rest d.persists ⟨_, d.comparison.initial, _, d.sorted⟩)

theorem tests {G : Prop} (a : G → EP P) (k : ¬ G → Exact P e lo) :
    (G ↔ ShiftTest P e) ∧ (G ↔ BeforeTest P e) := by
  exact ⟨⟨shiftTest ∘ a, fun t => Classical.byContradiction (fun b => (k b).fails (.inl t))⟩,
    ⟨beforeTest ∘ a, fun t => Classical.byContradiction (fun b => (k b).fails (.inr t))⟩⟩

theorem full :
    let G := ∀ (I : Type u) (Q : Spec I), EP Q
    (G ↔ ShiftTest system none) ∧ (G ↔ BeforeTest system none) :=
  tests NormalTelescope.systemEP (universal 0).mp

theorem star :
    (EP Delay.P ↔ ShiftTest Delay.P ()) ∧ (EP Delay.P ↔ BeforeTest Delay.P ()) :=
  tests id (single 0).mp

end FrontierResearch.PredicateHead
