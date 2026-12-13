import FrontierResearch.BlockedCalls.Handler

namespace FrontierResearch.BlockedCalls
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection

private def returnsZero : Tm S → Bool
  | var 0 => true
  | _ => false

/-- No syntactic literal identity, including in an annotation. -/
def FreeOfId : Tm S → Bool
  | var _ | sort _ => true
  | app f a | pi f a => FreeOfId f && FreeOfId a
  | lam L b => FreeOfId L && FreeOfId b && !returnsZero b

private theorem parts {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  Bool.and_eq_true _ _ |>.mp h

private theorem zeroIff (b : Tm S) : returnsZero b = true ↔ b = var 0 := by
  cases b with
  | var i => cases i <;> simp [returnsZero]
  | _ => simp [returnsZero]

private theorem renFree (m : Tm S) (ρ : Nat → Nat) : FreeOfId (m.ren ρ) = FreeOfId m := by
  induction m generalizing ρ with
  | var | sort => rfl
  | pi _ _ u v | app _ _ u v => simp only [ren,FreeOfId,u,v]
  | lam L b u v =>
    have e : returnsZero (b.ren (under ρ)) = returnsZero b := by
      cases b with
      | var j => cases j <;> rfl
      | _ => rfl
    simp only [ren,FreeOfId,u,v,e]

private theorem upFree (h : ∀ i, FreeOfId (σ i) = true) :
    ∀ i, FreeOfId (lift σ i) = true := by
  rintro (_|i)
  · rfl
  rw [lift,renFree,h]

private theorem freeSub (h : FreeOfId m = true) (p : ∀ i, FreeOfId (σ i) = true) :
    FreeOfId (m.sub σ) = true := by
  induction m generalizing σ with
  | var => exact p _
  | sort => rfl
  | app _ _ u v =>
    exact Bool.and_eq_true _ _ |>.mpr ⟨u (parts h).1 p,v (parts h).2 p⟩
  | pi _ _ u v =>
    exact Bool.and_eq_true _ _ |>.mpr ⟨u (parts h).1 p,v (parts h).2 (upFree p)⟩
  | lam L b u v =>
    obtain ⟨k,t⟩ := parts h
    obtain ⟨x,y⟩ := parts k
    have f : returnsZero (b.sub (lift σ)) = false := by
      cases e : returnsZero (b.sub (lift σ)) with
      | false => rfl
      | true =>
        cases (fresh σ).fixed ((zeroIff _).mp e)
        cases t
    simp only [sub,FreeOfId,u x p,v y (upFree p),f]; rfl

private theorem freeStep (h : FreeOfId m = true) (k : WeakHead.Step m n) :
    FreeOfId n = true := by
  induction k with
  | root =>
    obtain ⟨l,r⟩ := parts h
    apply freeSub (parts (parts l).1).2
    rintro (_|i)
    · exact r
    rfl
  | left _ ih => exact Bool.and_eq_true _ _ |>.mpr ⟨ih (parts h).1,(parts h).2⟩

theorem freeHead (h : FreeOfId m = true) (p : Head m n) : FreeOfId n = true := by
  induction p with
  | nil => exact h
  | cons e _ ih => exact ih (freeStep h e)

private theorem noWrap (h : FreeOfId m = true) (w : Wrap i m Y) : False := by
  induction w with
  | here => have k := (parts (parts (parts h).1).1).2; cases k
  | left _ ih | dom _ ih => exact ih (parts h).1
  | right _ ih | cod _ ih => exact ih (parts h).2
  | body _ ih => exact ih (parts (parts h).1).2
  | ann _ ih => exact ih (parts (parts h).1).1

private theorem direct (h : FreeOfId m = true) (q : Report X m) :
    DirectDemand.Select X m ∧ FreeOfId X = true := by
  induction m with
  | sort | var => cases q
  | app _ _ u v | pi _ _ u v =>
    rcases q with q|q
    · exact (u (parts h).1 q).imp_left Or.inl
    exact (v (parts h).2 q).imp_left Or.inr
  | lam L b u v =>
    obtain ⟨l,r⟩ := parts (parts h).1
    rcases q with q|q|q
    · cases q with
      | direct k => exact ⟨.inl ⟨rfl,k⟩,l⟩
      | wrap w => exact (noWrap r w).elim
    · exact (u l q).imp_left fun z => .inr (.inl z)
    exact (v r q).imp_left fun z => .inr (.inr z)

private theorem usable (a : Acc DirectDemand.Next m) (h : FreeOfId m = true) : Acc Project m := by
  induction a with
  | intro m _ ih =>
    constructor
    rintro X ⟨_,_,p,q⟩
    obtain ⟨d,y⟩ := direct (freeHead h p) q
    exact ih X ⟨_,_,p,d⟩ y

theorem cleanOfFree (d : D P Γ m T) (h : FreeOfId m = true) : Clean m := by
  intro X q
  obtain ⟨p,k⟩ := direct h q
  exact usable (DirectDemand.child (DirectDemand.record d) p) k

theorem noSupplies (h : FreeOfId m = true) (Y : Tm S) : ¬ Need Y m := by
  rintro ⟨_,_,_,p,q,r⟩
  have f := freeHead h p
  clear p h r
  generalize e : ident Y = a at q
  induction q with
  | root =>
    subst_vars
    have k := (parts (parts f).2).2
    cases k
  | left _ ih => exact ih (parts f).1 e

end FrontierResearch.BlockedCalls
