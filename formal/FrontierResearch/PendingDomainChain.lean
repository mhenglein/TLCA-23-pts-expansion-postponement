import FrontierResearch.PendingDomainEvent

namespace FrontierResearch.PendingDomain
open Tm Regular
open RigidPrefix (Accept Fits weight free)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e s t : S} {A V W : Tm S}
  {u v c d g h m n r w x y z : Tm S} {i : Nat}

def NoExit (P : Spec S) (A : Tm S) :=
  ¬ Accept P 0 A ∧ ¬ Reaches P A (Find (Open P))

theorem NoExit.keep (g : NoExit P m) (h : Walk P 0 m n) : NoExit P n := by
  refine ⟨fun u => g.1 (acceptBefore h u), ?_⟩
  rintro ⟨_, v, z⟩
  exact g.2 ⟨_, h.trans v, z⟩

theorem NoExit.any (g : NoExit P m) (i : Nat) : Reaches P m (Pending P i) := by
  have v := g.1
  have e : m = up 0 m := by
    rw [up]
    simp only [Nat.zero_add]
    exact (Spines.renId _).symm
  rw [e] at v
  obtain ⟨_, t, h⟩ := expose v
  exact (nest t h i).resolve_left g.2

structure Segment (P : Spec S) (m n : Tm S) : Prop where
  walk : Walk P 0 m n
  pending : Pending P (count P 0 m + 1) 0 n
  larger : count P 0 m < weight P 0 n
  copies : Copy P 0 m n
  inserts : Insert P 0 m n

theorem NoExit.next (g : NoExit P m) : ∃ n, Segment P m n := by
  obtain ⟨n, t, d⟩ := g.any (count P 0 m + 1)
  have u : count P 0 m < weight P 0 n := tall d
  exact ⟨n, t, d, u, copy t (Nat.lt_of_lt_of_le u (upper _ _ _)),
    insert t (Nat.lt_of_le_of_lt (upper _ _ _) u)⟩

/-- The context and sort stay fixed. No extra arguments or free variables
    are added to the original expression. -/
def Growing (P : Spec S) (Γ : List (Tm S)) (m : Tm S) (s : S) :=
  ∃ c : Nat → Tm S, c 0 = m ∧ ∀ i, R P Γ (c i) (sort s) ∧
    Walk P 0 m (c i) ∧ Segment P (c i) (c (i+1)) ∧ i ≤ count P 0 (c i)

theorem grow (g : NoExit P m) (x : R P Γ m (sort s)) : Growing P Γ m s := by
  let W := {n : Tm S // Walk P 0 m n}
  have step : ∀ v : W, ∃ w : W, Segment P v.val w.val := by
    intro v
    obtain ⟨n, d⟩ := (g.keep v.property).next
    exact ⟨⟨n, v.property.trans d.walk⟩, d⟩
  let c : Nat → W := Nat.rec ⟨m, .id⟩ (fun _ v => Classical.choose (step v))
  have seg : ∀ i, Segment P (c i).val (c (i+1)).val := fun i => Classical.choose_spec (step (c i))
  refine ⟨fun i => (c i).val, rfl, fun i =>
    ⟨(c i).property.sorting x, (c i).property, seg i, ?_⟩⟩
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    exact Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_trans (seg i).larger (upper _ _ _))

theorem fork (x : R P Γ A (sort s)) (r : Red A V) (d : ¬ Fits P 0 A V) :
    (∃ m, Walk P 0 A m ∧ R P Γ m (sort s) ∧ Find (Open P) 0 m) ∨ Growing P Γ A s := by
  by_cases t : Reaches P A (Find (Open P))
  · obtain ⟨_, h, u⟩ := t
    exact .inl ⟨_, h, h.sorting x, u⟩
  exact .inr (grow ⟨fun y => d (y.fits r), t⟩ x)

end FrontierResearch.PendingDomain
