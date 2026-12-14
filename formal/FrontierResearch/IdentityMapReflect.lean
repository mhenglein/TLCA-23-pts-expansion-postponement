import FrontierResearch.IdentityMapFrame

namespace FrontierResearch.IdentityMap
open Tm Regular SortWitness WeakHead
open Uniqueness (view lookupEq piParts)
open SortArgument (five)
universe u
variable {S : Type u} {P : Spec S} {e : S} {Γ : List (Tm S)}
  {σ : Nat → Tm S} {I A W m T t : Tm S}

private def Images (Γ : List (Tm S)) (σ : Nat → Tm S) (e : S) :=
  ∀ i, (∃ j, σ i = var j) ∨ (σ i = H e ∧ Lookup Γ i (F e))

/-- The only new head step in a typed term is F u ↦ u. Its result
    has sort e. Thus it cannot be the function of a further call. -/
private theorem pull (ax : P.ax e e) (w : Images Γ σ e)
    (d : D P Γ m T) (s : Step (m.sub σ) t) :
    ∃ n, t = n.sub σ ∧ (Red m n ∨ (D P Γ n (sort e) ∧ Conv (sort e) T)) := by
  induction m generalizing T t with
  | var i =>
    change Step (σ i) t at s
    rcases w i with ⟨_,q⟩ | ⟨q,_⟩ <;> rw [q] at s <;> cases s
  | app f a ih _ =>
    cases view d with
    | @app _ _ L E _ df da c =>
      change Step (app (f.sub σ) (a.sub σ)) t at s
      generalize eq : f.sub σ = g at s
      cases s with
      | root =>
        cases f with
        | var i =>
          change σ i = _ at eq
          rcases w i with ⟨_,q⟩ | ⟨q,l⟩
          · rw [q] at eq; cases eq
          rw [q] at eq; cases eq
          cases view df with
          | varAt k p =>
            rw [lookupEq k l] at p
            have z := piParts p
            exact ⟨a,rfl,.inr ⟨.conv rfl da ((valid d).sorts ax) z.1.symm,
              (convSub z.2 (single a)).trans c⟩⟩
        | lam B b =>
          change lam _ _ = _ at eq
          cases eq
          exact ⟨b.inst a,(sub_inst _ _ _).symm,.inl .beta⟩
        | _ => cases eq
      | left h =>
        subst g
        obtain ⟨n,rfl,k⟩ := ih df h
        rcases k with r | ⟨_,p⟩
        · exact ⟨_,rfl,.inl (.app r .refl)⟩
        obtain ⟨_,q,r⟩ := p.join
        obtain ⟨_,_,u,_⟩ := r.pi_inv
        cases q.fromSort.symm.trans u
  | _ => cases s

private theorem reflectStep (ax : P.ax e e) (w : Images Γ σ e)
    (d : D P Γ m T) (s : Step (m.sub σ) t) :
    ∃ n U, t = n.sub σ ∧ D P Γ n U := by
  obtain ⟨n,rfl,l⟩ := pull ax w d s
  rcases l with r | ⟨h,_⟩
  · exact ⟨_,_,rfl,Subject.reduction d r⟩
  · exact ⟨_,_,rfl,h⟩

private theorem noCall (ax : P.ax e e) (n : NoPi I)
    (d : D P (A :: I :: W :: F e :: Γ) m T)
    (h : Sees 1 (m.sub (lift (lift (specialize e))))) : False := by
  have w : Images (A :: I :: W :: F e :: Γ) (lift (lift (specialize e))) e := by
    rintro (_|_|_|_|i)
    · exact .inl ⟨_,rfl⟩
    · exact .inl ⟨_,rfl⟩
    · exact .inl ⟨_,rfl⟩
    · exact .inr ⟨rfl,.succ (.succ (.succ .zero))⟩
    · exact .inl ⟨_,rfl⟩
  generalize eq : m.sub _ = v at h
  induction h generalizing m T with
  | next s _ ih =>
    rw [← eq] at s
    obtain ⟨_,_,p,g⟩ := reflectStep ax w d s
    exact ih g p.symm
  | here =>
    cases m with
    | var i => rcases i with _|_|_|_|i <;> cases eq
    | app f a =>
      have b : f = var 1 := by
        have q := (Tm.app.inj eq).1
        cases f with
        | var i => rcases i with _|_|_|_|i <;> first | rfl | cases q
        | _ => cases q
      subst f
      cases view d with
      | app df _ _ =>
        cases view df with
        | varAt k p =>
          rw [lookupEq k (.succ .zero)] at p
          have l := Spines.convRen p Nat.pred
          rw [Thin.lower] at l
          have z := Spines.convRen l Nat.pred
          rw [Thin.lower] at z
          exact transferPi n z .refl
    | _ => cases eq

/-- Even an ordinarily typed earlier body cannot specialize to a term
    convertible to the five-node body. No restriction on W is needed. -/
theorem fresh (ax : P.ax e e) (n : NoPi I)
    (d : D P (I :: W :: F e :: Γ) m T) :
    ¬ Conv (m.sub (lift (specialize e))) (five e) := by
  intro c
  obtain ⟨_,r,l⟩ := c.join
  cases SortArgument.fixed l
  have h := observes (i := 0) r
  clear c r l
  have w : Images (I :: W :: F e :: Γ) (lift (specialize e)) e := by
    rintro (_|_|_|i)
    · exact .inl ⟨_,rfl⟩
    · exact .inl ⟨_,rfl⟩
    · exact .inr ⟨rfl,.succ (.succ .zero)⟩
    · exact .inl ⟨_,rfl⟩
  generalize eq : m.sub _ = v at h
  induction h generalizing m T with
  | next s _ ih =>
    rw [← eq] at s
    obtain ⟨_,_,p,g⟩ := reflectStep ax w d s
    exact ih g p.symm
  | found b =>
    cases m with
    | var i =>
      rcases i with _|_|_|i <;> cases eq
      cases b with
      | next s => cases s
    | lam L a =>
      change lam _ _ = _ at eq
      cases eq
      cases view d with
      | abs g _ _ => exact noCall ax n g b
    | _ => cases eq

end FrontierResearch.IdentityMap
