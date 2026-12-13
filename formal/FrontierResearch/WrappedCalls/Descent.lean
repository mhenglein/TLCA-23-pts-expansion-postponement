import FrontierResearch.WrappedCalls.Record

namespace FrontierResearch.WrappedCalls.Descent
open Tm Projection TwinStream HeadFrame Supply Occurrence Regular Uniqueness Record
universe u
variable {S : Type u} {m n X Y A B b T : Tm S} {P : Spec S} {Γ : List (Tm S)}
  {eq : Bool}

private theorem det {p : Tm S} (h : WeakHead.Step m n) (q : WeakHead.Step m p) : n = p := by
  induction h generalizing p with
  | root =>
    cases q with
    | root => rfl
    | left e => cases e
  | left e ih =>
    cases q with
    | root => cases e
    | left g => rw [ih g]

theorem suffix (p : Head m n) (q : Head m (pi A B)) : Head n (pi A B) := by
  induction p with
  | nil => exact q
  | cons e _ ih =>
    cases q with
    | nil => cases e
    | cons k t => cases det e k; exact ih t

theorem clearSuffix (p : Head m n) (c : Clear eq m) : Clear eq n := by
  have back : ∀ y, Active y n → Active y m := by
    rintro y ⟨d,x,z,h,j,r⟩
    exact ⟨d,x,z,p.trans h,j,r⟩
  cases eq
  · exact fun _ v => c _ (back _ v)
  · exact Acc.intro _ (fun y v => Acc.inv (show Acc Blocked m from c) ⟨back _ v.1,v.2⟩)

/-- A raw choice at a lambda. For true, the actual identity annotation
    is reached by head steps from a renaming of the outer annotation.
    This includes weakening by the number of intervening binders and zero steps.
    For false, the identity annotation is unrestricted. -/
def Call (eq : Bool) (X b : Tm S) :=
  Demand.Uses 0 b ∨ ∃ Y, Wrap 0 b Y ∧ (eq = true → ∃ ρ, Back ρ ∧ Head (X.ren ρ) Y)

def Select (eq : Bool) (X : Tm S) : Tm S → Prop
  | var _ | sort _ => False
  | app f a | pi f a => Select eq X f ∨ Select eq X a
  | lam A b => (X = A ∧ Call eq A b) ∨ Select eq X A ∨ Select eq X b

def Move (eq : Bool) (X m : Tm S) :=
  ∃ A B, Head m (pi A B) ∧ Select eq X (pi A B)

/-- This is the restricted relation, not the definition of a Q038 move. -/
def Next (eq : Bool) (X m : Tm S) := Clear eq m ∧ Move eq X m

/-- For descent only, allow undoing a renaming of the reported
    annotation. This larger choice relation commutes with weakening. -/
def Pick (eq : Bool) (X : Tm S) : Tm S → Prop
  | var _ | sort _ => False
  | app f a | pi f a => Pick eq X f ∨ Pick eq X a
  | lam A b => (∃ ρ Z, Back ρ ∧ Head (X.ren ρ) Z ∧ Want eq A b Z) ∨ Pick eq X A ∨ Pick eq X b

private theorem liftSelect (s : Select eq X m) : Pick eq X m := by
  induction m with
  | var | sort => cases s
  | pi _ _ u v | app _ _ u v => exact Or.imp u v s
  | lam A b u v =>
    rcases s with ⟨rfl,k⟩|q
    · left
      have idBack : Back id := ⟨id,fun _ => rfl⟩
      rcases k with d|⟨Y,w,h⟩
      · exact ⟨id,X,idBack,by rw [Spines.renId]; exact .nil,.direct d⟩
      cases eq
      · exact ⟨id,X,idBack,by rw [Spines.renId]; exact .nil,.wrap w⟩
      · obtain ⟨ρ,r,p⟩ := h rfl
        exact ⟨_,_,r,p,.wrap w⟩
    · exact .inr (Or.imp u v q)

private theorem liftPick {ρ} (r : Back ρ) (s : Pick eq X m) : Pick eq X (m.ren ρ) := by
  induction m generalizing ρ with
  | var | sort => cases s
  | app _ _ u v => exact Or.imp (u r) (v r) s
  | pi _ _ u v => exact Or.imp (u r) (v r.up) s
  | lam A b u v =>
    rcases s with ⟨τ,Z,k,d,w⟩|q
    · obtain ⟨v,t,p⟩ := w.ren r
      have j := d.ren v
      rw [ren_ren] at j
      exact .inl ⟨_,_,k.comp t,j,p⟩
    · exact .inr (Or.imp (u r) (v r.up) q)

theorem child (d : Safe eq m) (g : Pick eq X m) : Acc (Next eq) X := by
  induction d generalizing X with
  | var | sort => cases g
  | app _ _ u v | pi _ _ u v => exact Or.elim g u v
  | lam _ _ _ _ u v ih =>
    rcases g with ⟨ρ,Z,k,d,w⟩|q
    · constructor
      rintro y ⟨h,A,B,r,s⟩
      obtain ⟨τ,j⟩ := k
      exact ih _ w _ _ (suffix d (r.ren ρ)) (clearSuffix d (ofRename j h))
        (liftPick ⟨τ,j⟩ (liftSelect s))
    · exact Or.elim q u v

theorem accessible (eq : Bool) (g : D P Γ m T) : Acc (Next eq) m := by
  constructor
  rintro x ⟨c,_,_,h,s⟩
  exact child (Record.head c P g (ofTyping eq g) h) (liftSelect s)

private theorem selected (g : D P Γ m T) (s : Select eq X m) : Typed P X := by
  induction m generalizing Γ T with
  | var | sort => cases s
  | app _ _ u v =>
    cases view g with
    | app h k _ => exact Or.elim s (u h) (v k)
  | pi _ _ u v =>
    cases view g with
    | prod h k _ _ => exact Or.elim s (u h) (v k)
  | lam _ _ u v =>
    cases view g with
    | abs h k _ =>
      obtain ⟨_,p⟩ := domain k
      rcases s with ⟨rfl,_⟩|q
      · exact ⟨_,_,p⟩
      · exact Or.elim q (u p) (v h)

theorem nextTyped (g : Typed P m) (w : Move eq X m) : Typed P X := by
  obtain ⟨_,_,d⟩ := g
  obtain ⟨_,_,p,q⟩ := w
  exact selected (Subject.reduction d p.red) q

/-- Every tail of a putative infinite chain meets a failed check.
    No assumption about repeated positions, finite tables or closed terms. -/
theorem obstruction (W : Nat → Tm S) (g : D P Γ (W 0) T)
    (c : ∀ i, Move eq (W (i+1)) (W i)) (n : Nat) :
    ∃ j, n ≤ j ∧ ¬ Clear eq (W j) := by
  have t : ∀ i, Typed P (W i) := by
    intro i
    induction i with
    | zero => exact ⟨_,_,g⟩
    | succ i ih => exact nextTyped ih (c i)
  obtain ⟨_,_,u⟩ := t n
  suffices ∀ x, Acc (Next eq) x → ∀ i, n ≤ i → W i = x →
      ∃ j, n ≤ j ∧ ¬ Clear eq (W j) from this _ (accessible eq u) n (Nat.le_refl _) rfl
  intro x a
  induction a with
  | intro x _ ih =>
    rintro i p rfl
    by_cases h : Clear eq (W i)
    · exact ih _ ⟨h,c i⟩ (i+1) (Nat.le_succ_of_le p) rfl
    · exact ⟨i,p,h⟩

theorem equalCase (W : Nat → Tm S) (g : D P Γ (W 0) T)
    (c : ∀ i, Move true (W (i+1)) (W i)) (n : Nat) :
    ∃ j, n ≤ j ∧ ¬ Acc Blocked (W j) := obstruction W g c n

theorem arbitraryCase (W : Nat → Tm S) (g : D P Γ (W 0) T)
    (c : ∀ i, Move false (W (i+1)) (W i)) (n : Nat) :
    ∃ j Y, n ≤ j ∧ Active Y (W j) := by
  obtain ⟨j,p,h⟩ := obstruction W g c n
  exact Classical.byContradiction fun no => h (fun y v => no ⟨j,y,p,v⟩)

theorem frameMove {s : S}
    (h : Head m (frame s A B ((X.ren Nat.succ).ren Nat.succ)
      (((X.ren Nat.succ).ren Nat.succ).ren Nat.succ))) :
    Move true ((X.ren Nat.succ).ren Nat.succ) m :=
  ⟨_,_,h,.inr (.inr (.inr (.inl ⟨rfl,.inr ⟨_,.here,
    fun _ => ⟨Nat.succ,⟨Nat.pred,fun _ => rfl⟩,.nil⟩⟩⟩)))⟩

end FrontierResearch.WrappedCalls.Descent
