import NeutralReflect
import FrontierResearch.PrincipalSupplySpine

/-! Normal representatives for contexts with possibly nonnormalizing entries. -/
namespace FrontierResearch.NeutralReflect
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

open PrincipalSupply (Weak WN Spine Principal Answer Found)
open NormalTelescope (Rules ClosedSpecializes)
open SingleChange (SomeSort)
variable {e : S}

theorem Map.answer (h : Map P Γ Δ σ) (v : Valid P .only Γ)
    (d : Answer P Δ (m.sub σ) (T.sub σ)) : Answer P Γ m T := by
  obtain ⟨_, c⟩ := h.decoder
  rcases d with ⟨_, _, x, y, z⟩ | ⟨_, x, z⟩
  · obtain ⟨U, rfl, a⟩ := reflect h v x
    exact .inl ⟨U, _, a, reflectSort h v y, c.reflect z⟩
  · exact .inr ⟨_, reflectSort h v x, c.reflect z⟩

/-- The larger context admits the C103 argument. The original may include
declarations without any normal form. Ordinary typing travels forward. -/
structure Cover (P : Spec S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  valid : Valid P .only Γ
  weak : Weak Δ
  target : Valid P .only Δ
  forward : MapTo P .ordinary Γ Δ σ
  back : Map P Γ Δ σ

def Covered (P : Spec S) (Γ : List (Tm S)) := ∃ Δ σ, Cover P Γ Δ σ

theorem basic (v : Valid P .only Γ) (w : Weak Γ) : Cover P Γ Γ var := by
  have d : Valid P .ordinary Γ :=
    ⟨fun l => Subject.sound (v.sorts l), fun l => Subject.sound (v.vars l)⟩
  exact ⟨v, w, v, ⟨d, fun l => by rw [sub_id]; exact d.vars l⟩, Map.same⟩

theorem empty (P : Spec S) : Cover P [] [] var :=
  basic ⟨fun x => .ax x, fun x => by cases x⟩ (fun x => by cases x)

theorem Covered.answer (r : Rules P e) (test : ClosedSpecializes P e)
    (c : Covered P Γ) (n : NF m) (d : D P Γ m T) : Answer P Γ m T := by
  obtain ⟨Δ, σ, h⟩ := c
  exact h.back.answer h.valid (PrincipalSupply.weak r test h.target h.weak
    (n.sub h.back.passive) (transport d h.forward))

theorem Covered.exact (r : Rules P e) (test : ClosedSpecializes P e)
    (c : Covered P Γ) (n : NF m) (k : NF T) (d : D P Γ m T) : R P Γ m T := by
  obtain ⟨_, x, j⟩ := (c.answer r test n d).matched
  exact .reduce rfl x (k.down j)

theorem Covered.persistent (r : Rules P e) (test : ClosedSpecializes P e)
    (c : Covered P Γ) (n : WN m) (d : D P Γ m (sort s)) :
    ∀ ⦃V⦄, Red m V → ∃ U, Red V U ∧ NF U ∧ R P Γ U (sort s) := by
  obtain ⟨U, k, w⟩ := n
  intro V l
  exact ⟨_, w.down ((Conv.red l).symm.trans (.red k)), w,
    (c.answer r test w (Subject.reduction d k)).sort⟩

theorem Covered.principal (r : Rules P e) (test : ClosedSpecializes P e)
    (c : Covered P Γ) (h : Principal P Γ f T) (d : D P Γ T (sort s)) : SomeSort P Γ T := by
  obtain ⟨_, _, a, b, _⟩ := (c.answer r test h.nf (Subject.sound h.typed)).sorted d
  exact ⟨_, _, h.greatest a, b⟩

theorem Covered.through (r : Rules P e) (test : ClosedSpecializes P e)
    (c : Covered P Γ) (d : Spine P Γ f T) :
    Principal P Γ f T ∧ (∃ s, D P Γ T (sort s)) ∧ SomeSort P Γ T := by
  have v : Valid P .only Γ := by obtain ⟨_, _, h⟩ := c; exact h.valid
  induction d with
  | start l =>
    obtain ⟨_, t⟩ := FailedReturn.assigned v l
    exact ⟨PrincipalSupply.entry v l, ⟨_, Subject.sound t⟩, _, _, .refl, t⟩
  | next _ j nf y i =>
    obtain ⟨h, ⟨_, t⟩, _⟩ := i
    obtain ⟨_, g⟩ := codomain (Subject.reduction t j.red)
    obtain ⟨_, u, k⟩ := (c.answer r test nf y).matched
    have w := h.step j nf u k
    have b := instantiate g y
    exact ⟨w, ⟨_, b⟩, c.principal r test w b⟩

end FrontierResearch.NeutralReflect
