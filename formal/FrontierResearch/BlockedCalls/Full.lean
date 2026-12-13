import FrontierResearch.BlockedCalls.Example

namespace FrontierResearch.BlockedCalls
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent
variable {s : S} {Δ : List (Tm S)}

/-- Check the actual annotations in every direct or wrapped
    call already visible. No comparison with the identity is made. -/
def Visible (m : Tm S) := ∀ X, Select false X m → Acc (Move false) X

private def Suitable (σ : Nat → Tm S) :=
  ∀ i ρ, Visible ((σ i).ren ρ) ∧ ∀ Y, (σ i).ren ρ ≠ ident Y

private theorem Suitable.up (g : Suitable σ) : Suitable (lift σ) := by
  rintro (_|i) ρ
  · exact ⟨(fun _ k => by cases k),fun _ e => by cases e⟩
  rw [lift,ren_ren]
  exact g _ _

private theorem old (g : Suitable σ) (h : Select false X (m.sub σ)) :
    (∃ Y τ, Suitable τ ∧ Select false Y m ∧ X = Y.sub τ) ∨ Acc (Move false) X := by
  induction m generalizing σ with
  | var i =>
    have j := (g i id).1
    rw [Spines.renId] at j
    exact .inr (j _ h)
  | sort => cases h
  | app f a u v =>
    rcases h with h|h
    · exact (u g h).imp_left fun ⟨_,_,w,k,e⟩ => ⟨_,_,w,.inl k,e⟩
    exact (v g h).imp_left fun ⟨_,_,w,k,e⟩ => ⟨_,_,w,.inr k,e⟩
  | pi A B u v =>
    rcases h with h|h
    · exact (u g h).imp_left fun ⟨_,_,w,k,e⟩ => ⟨_,_,w,.inl k,e⟩
    exact (v g.up h).imp_left fun ⟨_,_,w,k,e⟩ => ⟨_,_,w,.inr k,e⟩
  | lam A b u v =>
    rcases h with ⟨rfl,w|⟨Y,k,_⟩⟩|h|h
    · exact .inl ⟨_,_,g,.inl ⟨rfl,.inl (lifted w)⟩,rfl⟩
    · rcases origin k with ⟨_,_,_,t,_⟩|⟨⟨i,_,_,e,_⟩,_⟩
      · exact .inl ⟨_,_,g,.inl ⟨rfl,.inr ⟨_,t,by intro j; cases j⟩⟩,rfl⟩
      exact ((g i id).2 _ ((Spines.renId _).trans e)).elim
    · exact (u g h).imp_left fun ⟨_,_,w,k,e⟩ => ⟨_,_,w,.inr (.inl k),e⟩
    exact (v g.up h).imp_left fun ⟨_,_,w,k,e⟩ => ⟨_,_,w,.inr (.inr k),e⟩

private theorem childType (d : D P Γ m T) (h : Select false X m) : Typed P X ∧ Ready X := by
  induction m generalizing Γ T with
  | var | sort => cases h
  | app _ _ u v => cases view d with | app j k _ => exact Or.elim h (u j) (v k)
  | pi _ _ u v => cases view d with | prod j k _ _ => exact Or.elim h (u j) (v k)
  | lam _ _ u v =>
    cases view d with
    | abs j k _ =>
      obtain ⟨_,z⟩ := domain k
      rcases h with ⟨rfl,e|⟨_,t,_⟩⟩|h|h
      · exact ⟨⟨_,_,z⟩,readyRen (DirectDemand.required j .zero e)⟩
      · exact ⟨⟨_,_,z⟩,readyRen (t.ready j .zero).1⟩
      · exact u z h
      exact v j h

private theorem transport (d : D P Γ m T) (r : Ready m) (v : Acc (Move false) m)
    (g : Suitable σ) : Acc (Move false) (m.sub σ) := by
  induction v generalizing Γ T σ with
  | intro m _ ih =>
    constructor
    rintro X ⟨_,_,p,h⟩
    obtain ⟨_,_,k⟩ := r
    rw [same p (mapHead k σ) rfl rfl] at h
    rcases old g h with ⟨_,_,f,w,rfl⟩|a
    · obtain ⟨⟨_,_,t⟩,q⟩ := childType (Subject.reduction d k.red) w
      exact ih _ ⟨_,_,k,w⟩ t q f
    exact a

private theorem visibleSub (d : D P Γ m T) (h : Visible m) (g : Suitable σ) :
    Visible (m.sub σ) := by
  intro X k
  rcases old g k with ⟨_,_,f,w,rfl⟩|a
  · obtain ⟨⟨_,_,t⟩,q⟩ := childType d w
    exact transport t q (h _ w) f
  exact a

private theorem image (d : D P Γ a T) (c : Visible a) (z : ∀ Y, a ≠ ident Y) :
    Suitable (single a) := by
  rintro (_|i) ρ
  · refine ⟨?_,?_⟩
    · change Visible (a.ren ρ)
      rw [ren_as_sub]
      exact visibleSub d c (fun _ _ => ⟨(fun _ w => by cases w),fun _ e => by cases e⟩)
    intro Y e
    change a.ren ρ = ident Y at e
    cases a with
    | lam A b =>
      obtain ⟨_,k⟩ := Tm.lam.inj e
      have l : b = var 0 := by
        cases b with
        | var j => cases j <;> cases k; rfl
        | _ => cases k
      subst b
      exact z _ rfl
    | _ => cases e
  exact ⟨(fun _ w => by cases w),fun _ e => by cases e⟩

theorem fullTransfer (d : D P Γ m T) (r : Ready m) (v : Acc (Move false) m)
    (g : D P Δ a B) (c : Visible a) (z : ∀ Y, a ≠ ident Y) :
    Acc (Move false) (m.inst a) :=
  transport d r v (image g c z)


private theorem freeSelect (u : FreeOfId m = true) (w : Select false X m) :
    DirectDemand.Select X m ∧ FreeOfId X = true := by
  induction m with
  | var | sort => cases w
  | app _ _ x y | pi _ _ x y =>
    rcases w with w|w
    · exact (x ((Bool.and_eq_true _ _).mp u).1 w).imp_left Or.inl
    exact (y ((Bool.and_eq_true _ _).mp u).2 w).imp_left Or.inr
  | lam _ _ x y =>
    obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp u).1
    rcases w with ⟨rfl,t|⟨_,j,_⟩⟩|w|w
    · exact ⟨.inl ⟨rfl,t⟩,l⟩
    · exact (noWrap r j).elim
    · exact (x l w).imp_left fun z => .inr (.inl z)
    exact (y r w).imp_left fun z => .inr (.inr z)

private theorem freeVisible (d : D P Γ m T) (u : FreeOfId m = true) : Visible m := by
  intro X w
  obtain ⟨t,r⟩ := freeSelect u w
  have h := DirectDemand.child (DirectDemand.record d) t
  clear t w
  induction h with
  | intro x _ ih =>
    constructor
    rintro Y ⟨_,_,p,k⟩
    obtain ⟨j,l⟩ := freeSelect (freeHead r p) k
    exact ih _ ⟨_,_,p,j⟩ l

/-- Full Q038, including wrappers related only by conversion.
    Both open checks here use actual selections of X. -/
theorem fullEngine (U : Nat → Tm S) (d : D P (L :: Γ) (U 0) T)
    (u : FreeOfId (U 0) = true)
    (next : ∀ i, Head (U i) (app (var 0) (U (i+1))))
    (g : D P Γ (lam (sort s) b) L) (c : Visible b) (v : Acc (Move false) b)
    (i : Nat) : Acc (Move false) ((U i).inst (lam (sort s) b)) := by
  let f := lam (sort s) b
  let W := fun i => (U i).inst f
  have j : ∀ i, Head (W i) (app f (W (i+1))) :=
    fun i => mapHead (next i) (single f)
  constructor
  rintro X ⟨_,_,p,w⟩
  cases view g with
  | abs x _ _ =>
    have r := handlerReady W x j i ⟨_,_,p⟩
    have z : ∀ Y, f ≠ ident Y := by
      intro Y e
      unfold f at e
      cases e
      obtain ⟨_,_,k⟩ := r
      cases k with | cons a _ => cases a
    have l : Visible f := by
      intro Y k
      rcases k with ⟨rfl,_⟩|k|k
      · constructor
        rintro _ ⟨_,_,t,_⟩
        cases t with | cons a _ => cases a
      · cases k
      exact c _ k
    obtain ⟨⟨_,h⟩,a⟩ := unfolded U d u next (i+1)
    have cv : Visible (W (i+1)) := visibleSub h (freeVisible h a) (image g l z)
    have no : ∀ Y, W (i+1) ≠ ident Y := by
      intro Y e
      have k := j (i+1)
      rw [e] at k
      cases k with | cons t _ => cases t
    have y := fullTransfer x r v (instantiate h g) cv no
    exact y.inv ⟨_,_,suffix ((j i).trans (.cons .root .nil)) p,w⟩

private theorem limit (h : Acc (Walk Invoked) m) : Acc (Move false) m := by
  induction h with
  | intro m _ ih =>
    constructor
    rintro X ⟨_,_,p,k⟩
    obtain ⟨_,w,z⟩ := chosen k
    exact ih X ⟨⟨_,_,p⟩,_,_,p,w,z⟩

theorem Static.full (h : Static initial Invoked m) : Acc (Move false) m ∧ Visible m := by
  refine ⟨limit h.walk,?_⟩
  intro X k
  obtain ⟨_,w,z⟩ := chosen k
  exact limit (h.child w z)

end FrontierResearch.BlockedCalls

namespace FrontierResearch.BlockedCalls
open Tm WrappedCalls.Descent WrappedCalls.Projection Uniqueness
open Loop (Term s arr)
open Delay (P)

theorem allFull {b : Term} (g : D P [] (lam s b) (arr s s)) (c : Visible b)
    (v : Acc (Move false) b) (i : Nat) : Acc (Move false) ((program i).inst (lam s b)) :=
  fullEngine program (Subject.sound seed.1) seed.2 unfolding g c v i

/-- Two separate sufficient conditions checked on the open
    handler body alone. The input sort variable is still free. -/
theorem indexedTests {b : Term} (g : D P [] (lam s b) (arr s s)) (i : Nat) :
    (IdCheck b → Checked ((program i).inst (lam s b)) ∧ Acc Via ((program i).inst (lam s b))) ∧
    (Static initial Invoked b → Acc (Move false) ((program i).inst (lam s b))) := by
  constructor
  · intro h
    cases view g with
    | abs d _ _ =>
      exact ⟨indexedChecked g (h.clean d) (h.project d) (h.checked d) i,
        projected (indexed g (h.clean d) (h.project d) i)⟩
  exact fun h => allFull g h.full.2 h.full.1 i

end FrontierResearch.BlockedCalls
