import FrontierResearch.InteriorSupplyPermanent

namespace FrontierResearch.InteriorSupply
open Tm Regular
open NormalTelescope (Supply feed)
open HeadCall (CanType)
open ExtraArgument.Fixed (NF)
open ActualIdentity (body)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q t : S} {A L X : Tm S}
  {u v a b c d f g h n w x y : Tm S} {σ : Nat → Tm S} {i k l : Nat}

def redex (A b a : Tm S) := app (lam A b) a

/-- All surviving reducts retain the head redex and every
    argument. Only its annotation and body may change. -/
theorem retained (d : Supply P Δ Γ σ) (v : NF a)
    (t : Red (feed Δ σ (redex A b a)) n)
    (u : ¬ Red (feed Δ σ (b.inst a)) n) :
    ∃ L c, Red A L ∧ Red b c ∧ n = feed Δ σ (redex L c a) := by
  induction Δ generalizing σ n with
  | nil =>
    obtain ⟨_, _, p, q, y⟩ := Root.fromApp t
    cases v.frozen q
    obtain ⟨_, c, rfl, k, l⟩ := Root.fromLam p
    rcases y with rfl | ⟨_, _, e, h⟩
    · exact ⟨_, _, k, l, rfl⟩
    · cases e
      exact (u ((l.sub (single a)).trans h)).elim
  | cons X Δ ih =>
    obtain ⟨g, _, p, q, y⟩ := Root.fromApp t
    cases (d.nf 0 (Nat.zero_lt_succ _)).frozen q
    rcases y with rfl | ⟨_, _, e, h⟩
    · obtain ⟨_, _, k, l, rfl⟩ := ih d.older p (fun w => u (.app w .refl))
      exact ⟨_, _, k, l, rfl⟩
    · obtain ⟨_, _, _, _, rfl⟩ :=
        ih d.older p (fun w => u ((Red.app w .refl).trans (e ▸ (Red.beta.trans h))))
      cases Δ <;> cases e

theorem remove (x : CanType P Γ (feed Δ σ f)) : CanType P Γ f := by
  induction Δ generalizing σ with
  | nil => exact x
  | cons _ _ i =>
    obtain ⟨_, a⟩ := x
    obtain ⟨_, _, h, _⟩ := Pair.appInv a
    exact i ⟨_, h⟩

end FrontierResearch.InteriorSupply
