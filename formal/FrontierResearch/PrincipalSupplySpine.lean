import FrontierResearch.PrincipalSupplyContext

namespace FrontierResearch.PrincipalSupply
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open NormalTelescope (Rules ClosedSpecializes)
open SingleChange (SomeSort)
open TwinStream (Head)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e s t : S}
  {A B X T U f g b c a d n : Tm S} {i j k l : Nat}

/-- A neutral with a greatest R assignment under reduction. -/
structure Principal (P : Spec S) (Γ : List (Tm S)) (f T : Tm S) : Prop where
  nf : NF f
  head : NonLam f
  typed : R P Γ f T
  greatest : ∀ {U}, R P Γ f U → Red T U

theorem entry (v : Valid P .only Γ) (l : Lookup Γ i T) :
    Principal P Γ (var i) T :=
  ⟨.var, (by intro _ _ h; cases h), v.vars l, fun x => Pair.varInv x l⟩

theorem Principal.step (h : Principal P Γ f T) (j : Head T (pi A B))
    (n : NF a) (y : R P Γ a U) (c : Conv U A) : Principal P Γ (app f a) (B.inst a) := by
  refine ⟨.app h.nf n h.head, (by intro _ _ w; cases w),
    NormalTelescope.applyConv (.reduce rfl h.typed j.red) y c, ?_⟩
  intro X d
  obtain ⟨_, _, u, _, k⟩ := Pair.appInv d
  obtain ⟨_, _, eq, _, t⟩ := (j.factor (h.greatest u)).pi_inv
  cases eq
  exact (t.sub (single a)).trans k

theorem Principal.sorted (r : Rules P e) (test : ClosedSpecializes P e)
    (n : Weak Γ) (h : Principal P Γ f T) (d : D P Γ T (sort s)) : SomeSort P Γ T := by
  obtain ⟨_, _, a, b, _⟩ := (weak r test (valid h.typed) n h.nf (Subject.sound h.typed)).sorted d
  exact ⟨_, _, h.greatest a, b⟩

/-- Finite spines can require arbitrary head evaluation between
    applications. The argument typing is only ordinary. -/
inductive Spine (P : Spec S) (Γ : List (Tm S)) : Tm S → Tm S → Prop where
  | start {i T : _} : Lookup Γ i T → Spine P Γ (var i) T
  | next {f T A B a : Tm S} : Spine P Γ f T → Head T (pi A B) →
      NF a → D P Γ a A → Spine P Γ (app f a) (B.inst a)

theorem through (r : Rules P e) (test : ClosedSpecializes P e)
    (v : Valid P .only Γ) (n : Weak Γ) (d : Spine P Γ f T) :
    Principal P Γ f T ∧ (∃ s, D P Γ T (sort s)) ∧ SomeSort P Γ T := by
  induction d with
  | start l =>
    obtain ⟨_, t⟩ := FailedReturn.assigned v l
    exact ⟨entry v l, ⟨_, Subject.sound t⟩, _, _, .refl, t⟩
  | next _ j nf y i =>
    obtain ⟨h, ⟨_, t⟩, _⟩ := i
    obtain ⟨_, g⟩ := codomain (Subject.reduction t j.red)
    obtain ⟨_, u, c⟩ := (weak r test v n nf y).matched
    have w := h.step j nf u c
    have b := instantiate g y
    exact ⟨w, ⟨_, b⟩, w.sorted r test n b⟩

end FrontierResearch.PrincipalSupply
