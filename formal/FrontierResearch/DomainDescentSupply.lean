import FrontierResearch.DomainDescentClosed

namespace FrontierResearch.DomainDescent
open Tm Regular
open NormalTelescope (Tel Supply)
open ResidualCall (Answer)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {p s t : S} {A C X T U V E M : Tm S}
  {u v a b c d g h m r w x y z : Tm S} {σ τ : Nat → Tm S} {i k l : Nat}

/-- Keep the exact subject and literal sort. There is no restriction
    on the length of the source telescope or target context. -/
theorem instanceSort (z : Tel P Z) (d : Supply P Z Γ σ) (x : R P Z E (sort s))
    (g : ∀ {i A}, Lookup Z i A → Good P (A.sub σ) ∨ Answer P Γ (σ i) (A.sub σ)) :
    R P Γ (E.sub σ) (sort s) := by
  apply ResidualCall.Answer.sort
  apply ResidualCall.supply x
  refine ⟨d.valid, ?_⟩
  intro i A l
  rcases g l with k | t
  · obtain ⟨_, u⟩ := FailedReturn.assigned z.valid l
    obtain ⟨_, v, c⟩ := d.get l
    exact ⟨_, fits k (transport (Subject.sound u) (d.ordinary z)) c.symm, v⟩
  · exact t

theorem coveredSub {k} (x : Has P k Z m T) (h : Good P m)
    (w : ∀ i, i < Z.length → Good P (σ i)) : Good P (m.sub σ) := by
  let τ := fun i => if i < Z.length then σ i else var i
  have g : ∀ i, Good P (τ i) := by
    intro i
    unfold τ
    split
    · exact w i ‹_›
    · exact .var
  rw [NormalTelescope.scope x σ τ (fun i t => (if_pos t).symm)]
  exact h.sub (stable P) g

theorem declarations (z : Tel P Z) (d : Supply P Z Γ σ) (x : R P Z E (sort s))
    (t : ∀ {i A}, Lookup Z i A → Good P A)
    (w : ∀ i, i < Z.length → Good P (σ i)) : R P Γ (E.sub σ) (sort s) := by
  apply instanceSort z d x
  intro i A l
  obtain ⟨_, u⟩ := FailedReturn.assigned z.valid l
  exact .inl (coveredSub u (t l) w)

theorem allSub (z : Tel P Z) (d : Supply P Z Γ σ) (x : R P Z E (sort s))
    (t : ∀ {i A}, Lookup Z i A → Good P A)
    (w : ∀ i, i < Z.length → Good P (σ i)) (h : Good P E)
    (r : Red (E.sub σ) M) : R P Γ M (sort s) :=
  keep (coveredSub x h w) (declarations z d x t w) r

theorem single (x : D P Γ X (sort p)) (h : Good P X)
    (y : R P Γ a V) (c : Conv X V) (b₀ : R P (X :: Γ) b T) :
    ∃ U, Red (T.inst a) U ∧ R P Γ (b.inst a) U :=
  (ResidualCall.replace b₀ ⟨_, fits h x c, y⟩).finish

theorem common (x : D P [] X (sort p)) (h : Good P X)
    (d : R P [X] C (sort s)) (y : R P [] a V) (c : Conv X V) :
    R P [] (C.inst a) (sort s) :=
  Repair.exactSort (single x h y c d)

end FrontierResearch.DomainDescent
