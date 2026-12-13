import FrontierResearch.BlockedCalls.Consequence

namespace FrontierResearch.BlockedCalls
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent

/-- A raw condition. The first product of the report is an instance
    of the first product wanted by the selection. No typing, lifting,
    or alignment of their head paths is required. -/
def InstanceOf (X Y : Tm S) :=
  ∀ A B, Head X (pi A B) → ∃ σ, Head Y ((pi A B).sub σ)

def Via (X m : Tm S) := ∃ Y, Project Y m ∧ InstanceOf X Y

private theorem through (z : InstanceOf X Y) (σ : Nat → Tm S) :
    InstanceOf X (Y.sub σ) := by
  intro A B p
  obtain ⟨τ,h⟩ := z _ _ p
  have d := mapHead h σ
  rw [sub_sub] at d
  exact ⟨_,d⟩

theorem projected (g : Acc Project m) : Acc Via m := by
  induction g with
  | intro m _ ih =>
    constructor
    rintro X ⟨Y,t,u⟩
    have q := ih _ t
    constructor
    rintro Z ⟨V,⟨A,B,h,s⟩,v⟩
    obtain ⟨σ,k⟩ := u _ _ h
    obtain ⟨τ,p⟩ := s.sub σ
    exact q.inv ⟨_,⟨_,_,k,p⟩,through v τ⟩

private theorem matchReport (s : Select true X m) : ∃ Y, Report Y m ∧ InstanceOf X Y := by
  induction m with
  | var | sort => cases s
  | app _ _ u v | pi _ _ u v =>
    rcases s with h|h
    · obtain ⟨_,r,k⟩ := u h; exact ⟨_,.inl r,k⟩
    · obtain ⟨_,r,k⟩ := v h; exact ⟨_,.inr r,k⟩
  | lam L b u v =>
    rcases s with ⟨rfl,d|⟨Y,w,c⟩⟩|h|h
    · exact ⟨_,.inl (.direct d),fun _ _ j => ⟨var,by rw [sub_id]; exact j⟩⟩
    · obtain ⟨ρ,_,k⟩ := c rfl
      refine ⟨_,.inl (.wrap w),?_⟩
      intro A B j
      exact ⟨_,by rw [← ren_as_sub]; exact suffix k (j.ren ρ)⟩
    · obtain ⟨_,r,k⟩ := u h; exact ⟨_,.inr (.inl r),k⟩
    · obtain ⟨_,r,k⟩ := v h; exact ⟨_,.inr (.inr r),k⟩

theorem matching (s : Move true X m) : Via X m := by
  obtain ⟨_,_,h,k⟩ := s
  obtain ⟨_,r,j⟩ := matchReport k
  exact ⟨_,⟨_,_,h,r⟩,j⟩

def Universal (P : Spec S) (r : Tm S → Tm S → Prop) :=
  ∀ {Γ m T}, D P Γ m T → Acc r m

private theorem useRecord (u : Universal P Blocked) (g : D P Γ m T)
    (r : Record.Safe true m) (d : Report Y m) : Acc Project Y := by
  induction r generalizing Γ T Y with
  | var | sort => cases d
  | app _ _ x y =>
    cases view g with | app a b _ => exact Or.elim d (x a) (y b)
  | pi _ _ x y =>
    cases view g with | prod a b _ _ => exact Or.elim d (x a) (y b)
  | lam _ _ _ _ x y ih =>
    rcases d with w|d
    · obtain ⟨_,_,z⟩ := w.typed g
      constructor
      rintro V ⟨_,_,h,s⟩
      exact ih _ w _ _ h (u z) (Subject.reduction z h.red) s
    cases view g with
    | abs b p _ => obtain ⟨_,a⟩ := domain p; exact Or.elim d (x a) (y b)

/-- Quantify over all contexts of one fixed specification. -/
theorem equivalence (P : Spec S) :
    Universal P Blocked ↔ Universal P Project := by
  constructor
  · intro u Γ m T g
    constructor
    rintro Y ⟨_,_,h,s⟩
    exact useRecord u (Subject.reduction g h.red)
      (Record.head (eq := true) (u g) P g (Record.ofTyping true g) h) s
  · intro u Γ m T g
    constructor
    intro Y h
    obtain ⟨_,_,_,_,t⟩ := Chain.sorted g h.1.need
    exact (h.2 (u t)).elim

/-- Accessibility everywhere is equivalent to having no first edge. -/
theorem noEdge (P : Spec S) :
    Universal P Blocked ↔ ∀ {Γ m T Y}, D P Γ m T → ¬ Blocked Y m := by
  constructor
  · intro u Γ m T Y g h
    obtain ⟨_,_,_,_,t⟩ := Chain.sorted g h.1.need
    exact h.2 ((equivalence P).mp u t)
  · intro u Γ m T g
    exact .intro _ (fun _ h => (u g h).elim)

theorem viaIff (P : Spec S) : Universal P Blocked ↔ Universal P Via := by
  rw [equivalence]
  constructor
  · intro u Γ m T g; exact projected (u g)
  intro u Γ m T g
  have v := u g
  clear g
  induction v with
  | intro m _ ih =>
    exact .intro _ (fun x h => ih _ ⟨x,h,fun _ _ k => ⟨var,by rw [sub_id]; exact k⟩⟩)


/-- If a chain of full selections has a tail witnessed by Via, that
    tail forces the same new obstruction as matching selections. -/
theorem actual (W : Nat → Tm S) (g : D P Γ (W 0) T)
    (s : ∀ i, Move false (W (i+1)) (W i)) (n : Nat)
    (v : ∀ i, n ≤ i → Via (W (i+1)) (W i)) :
    ∃ Δ U, ∃ F : Nat → Tm S, Place (F 0) (W n) ∧ D P Δ (F 0) U ∧
      Fails (F 0) ∧ ∀ i, Loss P Δ (F (i+1)) (F i) := by
  have d : ∀ i, Typed P (W i) := by
    intro i
    induction i with
    | zero => exact ⟨_,_,g⟩
    | succ i ih => exact nextTyped ih (s i)
  have no : ¬ Acc Project (W n) := by
    intro h
    suffices ∀ x, Acc Via x → ∀ i, n ≤ i → W i ≠ x from
      this _ (projected h) n (Nat.le_refl _) rfl
    intro x a
    induction a with
    | intro x _ ih =>
      rintro i p rfl
      exact ih _ (v i p) _ (Nat.le_succ_of_le p) rfl
  obtain ⟨_,_,t⟩ := d n
  obtain ⟨_,p,_,_,u,f⟩ := fromProject t no
  obtain ⟨F,e,k⟩ := infiniteLoss u f
  exact ⟨_,_,F,by rwa [e],by rwa [e],by rwa [e],k⟩

end FrontierResearch.BlockedCalls
