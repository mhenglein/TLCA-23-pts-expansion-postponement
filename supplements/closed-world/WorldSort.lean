import WorldSingle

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

open LambdaInput (Cofinal)

/-- Sortable cofinally in each future context, with no uniform sort. -/
def Good (P : Spec S) (Γ : List (Tm S)) (A : Tm S) :=
  ∀ ⦃Δ ρ⦄, Map P Γ Δ ρ → Cofinal P Δ (A.ren ρ)

theorem Good.here (g : Good P Γ A) (v : World P Γ) : Cofinal P Γ A := by
  have h := g (Map.self v)
  rwa [renId] at h

theorem Good.move (g : Good P Γ A) (w : Map P Γ Δ ρ) : Good P Δ (A.ren ρ) := by
  intro Ξ τ z
  rw [ren_ren]
  exact g (w.thenMap z)

theorem Good.change (g : Good P Γ A) (p : Conv A X) : Good P Γ X := by
  intro Δ ρ w
  obtain ⟨_, q, y⟩ := (convRen p ρ).join
  exact ((g w).red q).back y

theorem Good.extend (g : Good P Γ A) (v : World P Γ)
    (d : R P Γ A (sort s)) : World P (A :: Γ) := by
  refine (extendIff d).mpr ⟨v, ?_⟩
  intro Δ p y
  have h := g (shrink p (v.down p y))
  rwa [renId] at h

theorem sortGood (x : P.ax e t) : Good P Γ (sort e) := by
  intro Δ ρ w X d
  change Red (sort e) X at d
  cases d.fromSort
  exact ⟨_, _, .refl, w.world.valid.sorts x⟩

/-- Endpoint restriction for the changed tests. A literal result sort
    need not have its own axiom. -/
def End (P : Spec S) (Γ : List (Tm S)) (A : Tm S) :=
  Good P Γ A ∨ ∃ s, Conv A (sort s)

theorem endSort (P : Spec S) (Γ : List (Tm S)) (e : S) : End P Γ (sort e) :=
  .inr ⟨_, .red .refl⟩

theorem End.change (g : End P Γ A) (p : Conv A X) : End P Γ X := by
  rcases g with h | ⟨_, c⟩
  · exact .inl (h.change p)
  · exact .inr ⟨_, p.symm.trans c⟩

theorem End.good (h : End P Γ A) (d : D P Γ A (sort s)) : Good P Γ A := by
  rcases h with g | ⟨_, c⟩
  · exact g
  obtain ⟨_, p, q⟩ := c.join
  cases q.fromSort
  obtain ⟨_, x⟩ := NormalTelescope.hasAxiom (Subject.reduction d p)
  exact (sortGood x).change c.symm

theorem arrowHandles (r : Rules P e) (g : Cofinal P Γ A) :
    Handles P Γ (pi A (sort e)) (sort e) := by
  intro X path
  obtain ⟨_, _, rfl, h, z⟩ := path.pi_inv
  cases z.fromSort
  obtain ⟨_, _, p, d⟩ := g h
  exact ⟨_, _, .pi p .refl, .refl, .prod d (.wk ((valid d).sorts r.ax) d) (r.rule _)⟩

theorem Good.arrow (r : Rules P e) (g : Good P Γ A) : Good P Γ (pi A (sort e)) := by
  intro Δ ρ w V p
  obtain ⟨_, _, q, z, y⟩ := arrowHandles r (g w) p
  cases z.fromSort
  exact ⟨_, _, q, y⟩

end FrontierResearch.ClosedWorld
