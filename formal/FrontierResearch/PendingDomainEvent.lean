import FrontierResearch.PendingDomainCopy

namespace FrontierResearch.PendingDomain
open Tm Regular
open InteriorSupply (residual)
open ResidualCall (Site)
open RigidPrefix (Covered Mark weight Visit)
universe u
variable {S : Type u} {P : Spec S} {q s t : S} {X Y : Tm S} {u v a d f g h m n x y z : Tm S}
  {i j k : Nat}

/-- The single contraction and the marked parallel step have the
    same endpoints. No identification of residual labels is required. -/
def Event (P : Spec S) (k : Nat) (f : Tm S → Nat) (m n : Tm S) :=
  ∃ X Y H, Walk P k m X ∧ Site H X Y ∧ Mark P k X Y ∧ Walk P k Y n ∧ f X < f Y

theorem event {f : Tm S → Nat} (h : Walk P k m n) (u : f m < f n) : Event P k f m n := by
  induction h with
  | id => exact (Nat.lt_irrefl _ u).elim
  | @step x y g t z i =>
    by_cases a : f x < f y
    · obtain ⟨_, s⟩ := DomainDescent.locate t
      exact ⟨_, _, _, g, s, z, .id, a⟩
    obtain ⟨_, _, _, d, s, q, j, v⟩ := i (by omega)
    exact ⟨_, _, _, d, s, q, .step j t z, v⟩

def Copy (P : Spec S) (k : Nat) (m n : Tm S) :=
  ∃ X Y H, Walk P k m X ∧ Site H X Y ∧ Mark P k X Y ∧ Walk P k Y n ∧
    count P k X < count P k Y ∧ 2 ≤ uses 0 H.body ∧ ¬ Covered P (k+H.ctx.length) H.arg

def Insert (P : Spec S) (k : Nat) (m n : Tm S) :=
  ∃ X Y H, Walk P k m X ∧ Site H X Y ∧ Mark P k X Y ∧ Walk P k Y n ∧
    weight P k X < weight P k Y ∧ ¬ Covered P (k+H.ctx.length) H.arg ∧
    ∃ j, 0 < j ∧ Visit P (k+H.ctx.length) (single H.arg) 0 H.body j

theorem copy (h : Walk P k m n) (u : count P k m < count P k n) : Copy P k m n := by
  obtain ⟨_, _, _, g, s, z, v, a⟩ := event (f := count P k) h u
  exact ⟨_, _, _, g, s, z, v, a, copySite s a⟩

theorem insert (h : Walk P k m n) (u : weight P k m < weight P k n) : Insert P k m n := by
  obtain ⟨_, _, _, g, s, z, v, a⟩ := event (f := weight P k) h u
  exact ⟨_, _, _, g, s, z, v, a, RigidPrefix.riseSite s a⟩

end FrontierResearch.PendingDomain
