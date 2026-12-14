import FrontierResearch.PendingDomainChain

namespace FrontierResearch.PendingDomain
open Tm Regular
open NormalTelescope (Supply)
open InteriorSupply (ann)
open ResidualCall (Site)
open RigidPrefix (Rigid Accept Fits)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e s t : S} {A B L X Y T U V E : Tm S}
  {u v a b c d g h m r w x y z : Tm S} {σ : Nat → Tm S} {i j k l : Nat}
  {Q G₀ : Nat → Tm S → Prop}

open RigidPrefix (Flat SupplyMap)

theorem Find.map (h : Find Q k m) (g : ∀ {k A}, Q k A → G₀ k A) : Find G₀ k m := by
  induction h with
  | root v => exact .root (g v)
  | fn _ i => exact .fn i
  | arg _ i => exact .arg i
  | ann _ i => exact .ann i
  | body _ i => exact .body i
  | dom _ i => exact .dom i
  | cod _ i => exact .cod i

/-- A test of raw reducts. Dependence is checked only on active calls.
    Duplication is allowed for arguments flat at the site depth. -/
structure Safe (A : Tm S) : Prop where
  active : ∀ {X}, Red A X → ¬ Find (fun k L => ¬ Rigid k L) 0 X
  copy : ∀ {X Y H}, Red A X → Site H X Y → 2 ≤ uses 0 H.body → Flat H.ctx.length H.arg

theorem Safe.accept (h : Safe A) : Accept P 0 A := by
  apply Classical.byContradiction
  intro v
  have g : NoExit P A := by
    refine ⟨v, ?_⟩
    rintro ⟨_, w, u⟩
    exact h.active w.red (u.map fun z => z.1)
  obtain ⟨_, d⟩ := g.next
  obtain ⟨_, _, _, w, r, _, _, _, u, j⟩ := d.copies
  rw [Nat.zero_add] at j
  exact j (h.copy w.red r u).covered

theorem Safe.compare (h : Safe A) (c : Conv V A) : Fits P 0 A V := by
  obtain ⟨_, l, t⟩ := c.join
  exact (RigidPrefix.Accept.fits h.accept t).trans (Fits.same.cut l)

theorem Safe.sub (h : Safe A) (x : R P (A :: Γ) b B) (y : R P Γ a V)
    (c : Conv V A) : ∃ U, Red (B.inst a) U ∧ R P Γ (b.inst a) U :=
  (RigidPrefix.replace x (k := 0) ⟨_, h.compare c, y⟩).finish

theorem all (h : Supply P Z Γ σ) (g : ∀ {i A}, Lookup Z i A → Safe (A.sub σ))
    (x : R P Z m T) : ∃ U, Red (T.sub σ) U ∧ R P Γ (m.sub σ) U := by
  have u : SupplyMap P 0 Z Γ σ := by
    refine ⟨h.valid, ?_⟩
    intro i A l
    obtain ⟨_, y, c⟩ := h.get l
    exact ⟨_, (g l).compare c, y⟩
  exact (RigidPrefix.supply x u).finish

theorem sorted (h : Supply P Z Γ σ) (g : ∀ {i A}, Lookup Z i A → Safe (A.sub σ))
    (x : R P Z E (sort s)) : R P Γ (E.sub σ) (sort s) := by
  obtain ⟨_, l, y⟩ := all h g x
  have e : Red (sort s) _ := l
  rwa [e.fromSort] at y

end FrontierResearch.PendingDomain
