import PacketLoop

/-! Reify all later visits at the same finite set of variables.
    The bound counts inputs inspected before the first product.
    Later visits may be arbitrarily long and can switch observers. -/
namespace FrontierResearch.Packet.Visits
open Tm Regular TwinStream HeadFrame WrappedCalls.Frames
open WrappedCalls.Descent (Call)
open WrappedCalls.Occurrence (Want Back)
universe u
variable {S : Type u} {P : Spec S} {s : S} {Γ : List (Tm S)}
  {m t w x y z A B F a b f : Tm S} {σ τ : Nat → Tm S} {ρ : Nat → Nat} {k : Nat}

def raiseBy (k : Nat) (m : Tm S) := m.ren (fun j => j + 2*k)

def layers : Nat → (Nat → Tm S) → Nat → Tm S
  | 0, σ => σ
  | k+1, σ => lift (lift (layers k σ))

private theorem layersOld (j k : Nat) (σ : Nat → Tm S) :
    layers k σ (j+2*k) = raiseBy k (σ j) := by
  induction k with
  | zero => simp only [layers,Nat.mul_zero,Nat.add_zero,raiseBy]; exact (Spines.renId _).symm
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,layers,lift,lift,ih,raiseBy,raiseBy,ren_ren,ren_ren]
    rfl

theorem layersSub (k : Nat) (m : Tm S) (σ : Nat → Tm S) :
    (raiseBy k m).sub (layers k σ) = raiseBy k (m.sub σ) := by
  rw [raiseBy,sub_ren,raiseBy,ren_sub]
  exact congrArg (fun θ => m.sub θ) (funext (fun j => layersOld j k σ))

private theorem raisesVisit (v : Visit (up x) m) (k : Nat) :
    Visit (raiseBy (k+1) x) (raiseBy k m) := by
  obtain ⟨A,Z,b,h,w⟩ := v
  let ρ := fun j => j + 2*k
  have back : Back ρ := ⟨fun i => i - 2*k,fun i => Nat.add_sub_cancel i _⟩
  have g : Want false (up x) b (up x) := by
    rcases w with v | ⟨_,u,_⟩
    · exact .direct v
    · exact .wrap u
  obtain ⟨_,_,r⟩ := g.ren back.up.up
  have j : Call false ((up x).ren (under (under ρ))) (b.ren (under (under (under ρ)))) := by
    generalize (up x : Tm S).ren _ = l at r
    rcases r with v | w
    · exact .inl v
    · exact .inr ⟨_,w,by intro k; cases k⟩
  have u : (up x).ren (under (under ρ)) = raiseBy (k+1) x := by
    rw [up,ren_ren,ren_ren,raiseBy]
    apply congrArg (fun r => x.ren r)
    funext i
    simp only [under,ρ]
    omega
  rw [← u]
  exact ⟨_,_,_,h.ren ρ,j⟩

private theorem plainLayers (v : Plain σ) (k : Nat) : Plain (layers k σ) := by
  induction k with
  | zero => exact v
  | succ _ ih => exact ih.up.up

theorem separated {ψ : Nat → Nat → Tm S} (v : Separate ψ) (k : Nat) :
    Separate (fun i => layers k (ψ i)) := by
  induction k with
  | zero => exact v
  | succ _ ih => exact ih.up.up

/-- A typed symbolic first product suffices for arbitrarily
    many later steps. The variable set stays fixed except for
    the two new binders at each visit. -/
theorem follow {ψ : Nat → Nat → Tm S} {W : Nat → Nat → Tm S}
    (d : D P Γ m t) (r : Ready m) (plain : ∀ i, Plain (ψ i))
    (first : ∀ i, Visit (up (W i 1)) (m.sub (ψ i)))
    (next : ∀ i j, Visit (up (W i (j+1))) (W i j)) (k : Nat) :
    ∃ Δ x T, Δ.length = Γ.length + 2*(k+1) ∧ D P Δ x T ∧ Ready x ∧
      ∀ i, x.sub (layers (k+1) (ψ i)) = raiseBy (k+1) (W i (k+1)) := by
  have advance {Ξ : List (Tm S)} {y Y : Tm S} {j : Nat} (a : D P Ξ y Y) (u : Ready y)
      (v : ∀ i, Visit (raiseBy (j+1) (W i (j+1))) (y.sub (layers j (ψ i)))) :
      ∃ Δ x T, Δ.length = Ξ.length + 2 ∧ D P Δ x T ∧ Ready x ∧
        ∀ i, x.sub (layers (j+1) (ψ i)) = raiseBy (j+1) (W i (j+1)) := by
    obtain ⟨_,_,x,_,_,h,_,g,b⟩ := recoverVisit a u (plainLayers (plain 0) j) (v 0)
    refine ⟨_,x,_,rfl,g,b,?_⟩
    intro i
    obtain ⟨_,_,_,_,_,l,p,_⟩ := recoverVisit a u (plainLayers (plain i) j) (v i)
    have eq := same h l rfl rfl
    cases eq
    exact p
  induction k with
  | zero =>
    apply advance (j := 0) d r
    intro i
    rw [show raiseBy 1 (W i 1) = up (W i 1) from by rw [raiseBy,up,ren_ren]]
    exact first i
  | succ k ih =>
    obtain ⟨Δ,x,T,l,g,h,q⟩ := ih
    obtain ⟨Ξ,y,U,e,z⟩ := advance (j := k+1) g h (fun i => by
      rw [q]
      exact raisesVisit (next i _) _)
    exact ⟨Ξ,y,U,by omega,z⟩

private theorem closed (d : D P [] m t) : Independent m :=
  fun τ => (NormalTelescope.scope d τ var (by intro i g; cases g)).trans (sub_id _)

private theorem context (d : D P [] A (sort s)) (n : Nat) :
    ∃ Γ, Γ.length = n+1 ∧ Valid P .ordinary Γ ∧ ∀ i, i ≤ n → Lookup Γ i A := by
  have e : A.ren Nat.succ = A := by rw [ren_as_sub,closed d _]
  induction n with
  | zero =>
    refine ⟨[A],rfl,(valid d).extend d,?_⟩
    intro i h
    have := Nat.eq_zero_of_le_zero h
    subst i
    have r : Lookup [A] 0 (A.ren Nat.succ) := .zero
    rwa [e] at r
  | succ n ih =>
    obtain ⟨Γ,y,h,k⟩ := ih
    have a := transport d (σ := var) (Δ := Γ) ⟨h,fun p => by cases p⟩
    rw [sub_id,sub_id] at a
    refine ⟨A :: Γ,by simp [y],h.extend a,?_⟩
    rintro (_|i) l
    · have r : Lookup (A :: Γ) 0 (A.ren Nat.succ) := .zero
      rwa [e] at r
    · have r : Lookup (A :: Γ) (i+1) (A.ren Nat.succ) := .succ (k i (by omega))
      rwa [e] at r

theorem opening (w : D P [] A (sort s)) (d : D P [] F (pi A (A.ren Nat.succ)))
    (l : D P [A] m t) (g : Stream F σ) (r : Ready (m.sub σ)) :
    ∃ Γ x T, D P Γ x T ∧ Ready x ∧ ∀ τ, Stream F τ → Head (m.sub τ) (x.sub τ) := by
  obtain ⟨_,_,h⟩ := r
  obtain ⟨L,U,u⟩ := reifyTyped (closed d) g h
  obtain ⟨n,z⟩ := u.typed
  obtain ⟨Γ,_,v,k⟩ := context w n
  have f := transport d (σ := var) (Δ := Γ) ⟨v,fun p => by cases p⟩
  rw [sub_id,sub_id] at f
  have p : MapTo P .ordinary [A] Γ var := by
    refine ⟨v,?_⟩
    intro i X q
    cases q with
    | zero =>
      rw [sub_id,ren_as_sub,closed w _]
      exact v.vars (k 0 (by omega))
    | succ t => cases t
  have y := transport l p
  rw [sub_id,sub_id] at y
  refine ⟨Γ,pi L U,_,z f k y,⟨_,_,.nil⟩,?_⟩
  intro τ e
  obtain ⟨_,step⟩ := u.run
  exact step τ (fun i _ => (e i).head)

private theorem after {X : Tm S} (v : Visit X m) (h : Head m x) : Visit X x := by
  obtain ⟨a,b,c,j,z⟩ := v
  exact ⟨_,_,_,WrappedCalls.Descent.suffix h j,z⟩

private theorem fixed {n : Nat} {α β : Nat → Tm S}
    (h : ∀ i, i < n → α i = β i) (k : Nat) :
    ∀ i, i < n + 2*k → layers k α i = layers k β i := by
  induction k with
  | zero => simp only [Nat.mul_zero,Nat.add_zero,layers]; exact h
  | succ k ih =>
    rintro (_|(_|i)) l
    · rfl
    · rfl
    · rw [layers,layers,lift,lift,lift,lift,ih i (by omega)]

private theorem restrict {ψ : Nat → Nat → Tm S} {L : Tm S} {q : Nat}
    (sep : Separate ψ) (d : D P Γ x t) (a : Observes L)
    (h : ∀ i, x.sub (layers k (ψ i)) = raiseBy k (L.sub (suffix (ψ i) q))) :
    q + 2*k < Γ.length := by
  have e : x = raiseBy k (L.ren (fun i => q+i)) := by
    apply (separated sep k).inj
    intro i
    rw [h,layersSub,sub_ren]
    rfl
  subst x
  apply Classical.byContradiction
  intro bad
  let α : Nat → Tm S := fun _ => var 0
  let β : Nat → Tm S := fun i => if i < q then var 0 else var 1
  have u := NormalTelescope.scope d (layers k α) (layers k β)
    (fun i v => fixed (α := α) (β := β) (n := q)
      (fun j b => by simp only [α,β,if_pos b]) k i (by omega))
  rw [layersSub,layersSub,sub_ren,sub_ren,raiseBy,raiseBy] at u
  have j := congrArg (fun t : Tm S => t.ren (fun r => r - 2*k)) u
  simp only [ren_ren,Nat.add_sub_cancel] at j
  have eq {x : Tm S} : x.ren (fun i => i) = x := Spines.renId x
  rw [eq,eq] at j
  have p : α (q+0) = β (q+0) := a j
  simp [α,β] at p

/-- A single terminating observation fixes a bound on the input
    indices, uniform in the number of later visits. The same
    symbolic computation is tested at separated alternatives. -/
theorem bound (w : D P [] A (sort s)) (d : D P [] F (pi A (A.ren Nat.succ)))
    (l : D P [A] m t) (g : Stream F σ) (r : Ready (m.sub σ)) :
    ∃ n, ∀ {ψ : Nat → Nat → Tm S} {W : Nat → Nat → Tm S},
      (∀ i, Stream F (ψ i)) → Separate ψ → (∀ i, W i 0 = m.sub (ψ i)) →
      (∀ i j, Visit (up (W i (j+1))) (W i j)) →
      ∀ {k q : Nat} {L : Tm S}, Observes L →
        (∀ i, W i (k+1) = L.sub (suffix (ψ i) q)) → q < n := by
  obtain ⟨Γ,y,T,a,b,u⟩ := opening w d l g r
  refine ⟨Γ.length,?_⟩
  intro ψ W st sep zero step k q L read endAt
  have plain (i) : Plain (ψ i) := by
    intro j
    obtain ⟨_,_,v⟩ := (st i j).isApp
    rw [v]
    constructor <;> intros _ _ e <;> cases e
  have first (i) : Visit (up (W i 1)) (y.sub (ψ i)) := by
    have p := step i 0
    rw [zero] at p
    exact after p (u _ (st i))
  obtain ⟨Δ,x,V,e,p,_,f⟩ := follow a b plain first step k
  have z := restrict (k := k+1) (q := q) sep p read (fun i => by rw [f,endAt])
  omega

private theorem frequent (L : List (Tm S)) (p : Nat → Tm S → Prop)
    (h : ∀ n, ∃ i, n ≤ i ∧ ∃ x, x ∈ L ∧ p i x) :
    ∃ x, ∀ n, ∃ i, n ≤ i ∧ p i x := by
  induction L with
  | nil =>
    obtain ⟨_,_,_,u,_⟩ := h 0
    cases u
  | cons x L ih =>
    by_cases k : ∀ n, ∃ i, n ≤ i ∧ p i x
    · exact ⟨x,k⟩
    apply ih
    intro n
    apply Classical.byContradiction
    intro z
    apply k
    intro a
    obtain ⟨i,w,y,m,r⟩ := h (max n a)
    rcases List.mem_cons.mp m with rfl | u
    · exact ⟨i,by omega,r⟩
    · exact (z ⟨i,by omega,y,u,r⟩).elim

/-- No fixed finite list of open expressions can account for
    successive visits on all the inputs. The list may be used in
    any order. There is no bound on the durations of the visits. -/
theorem noFiniteList (w : D P [] A (sort s)) (d : D P [] F (pi A (A.ren Nat.succ)))
    (g : Stream F σ)
    (sep : ∀ ρ : Nat → Nat, ρ 0 < ρ 1 → Separate (fun i => suffix σ (ρ i)))
    (W : Nat → Tm S) (step : ∀ i, Visit (up (W (i+1))) (W i))
    (L : List (Tm S))
    (h : ∀ i, ∃ m, m ∈ L ∧ (∃ t, D P [A] m t) ∧ Observes m ∧ W i = m.inst (σ i)) :
    False := by
  let fits (i : Nat) (m : Tm S) :=
    (∃ t, D P [A] m t) ∧ Observes m ∧ W i = m.sub (suffix σ i)
  have all (i) : ∃ m, m ∈ L ∧ fits i m := by
    obtain ⟨m,u,⟨t,l⟩,a,v⟩ := h i
    refine ⟨m,u,⟨_,l⟩,a,v.trans ?_⟩
    apply NormalTelescope.scope l
    intro j k
    have : j = 0 := by simp at k; exact k
    subst j
    rfl
  obtain ⟨m,p⟩ := frequent L fits (fun n => ⟨n,Nat.le_refl n,all n⟩)
  obtain ⟨o,_,⟨t,l⟩,_,e⟩ := p 0
  have ready : Ready (m.sub (suffix σ o)) := by
    obtain ⟨_,_,_,u,_⟩ := step o
    rw [← e]
    exact ⟨_,_,u⟩
  obtain ⟨n,b⟩ := bound w d l (g.suffixes o) ready
  have second (a) : ∃ i, a ≤ i ∧ ∃ x, x ∈ L ∧ fits i m ∧ fits (i+(n+1)) x := by
    obtain ⟨i,e,z⟩ := p a
    obtain ⟨x,t,u⟩ := all (i+(n+1))
    exact ⟨i,e,x,t,z,u⟩
  obtain ⟨x,r⟩ := frequent L (fun i y => fits i m ∧ fits (i+(n+1)) y) second
  obtain ⟨i,_,u,v⟩ := r 0
  obtain ⟨j,lt,a,c⟩ := r (i+1)
  let ρ := fun k : Nat => if k = 0 then i else j
  have ok (k) : fits (ρ k) m ∧ fits (ρ k + (n+1)) x := by
    unfold ρ
    split
    · exact ⟨u,v⟩
    · exact ⟨a,c⟩
  have z := b (W := fun i k => W (ρ i + k))
    (fun i => g.suffixes (ρ i)) (sep ρ lt) (fun k => (ok k).1.2.2)
    (fun i k => step (ρ i+k)) (q := n+1) (k := n) v.2.1 (fun k => by
      rw [(ok k).2.2.2]
      have r : suffix σ (ρ k + (n+1)) = suffix (suffix σ (ρ k)) (n+1) := by
        funext j
        simp only [suffix,Nat.add_assoc]
      rw [r])
  omega

end FrontierResearch.Packet.Visits

namespace FrontierResearch.Packet.Family
open Tm HeadFrame TwinStream WrappedCalls.Frames
open Loop (s arr)
variable {δ F T : Term} {P : Spec Unit}

theorem noFiniteObservers (u : Independent δ) (w : D P [] T s) (d : D P [] F (arr T T))
    (W : Nat → Term) (step : ∀ i, Visit (up (W (i+1))) (W i))
    (L : List Term)
    (h : ∀ i, ∃ m, m ∈ L ∧ (∃ t, D P [T] m t) ∧ Observes m ∧ W i = m.inst (stage δ F i)) :
    False := by
  have c : Independent F := fun τ =>
    (NormalTelescope.scope d τ var (by intro i g; cases g)).trans (sub_id _)
  exact Visits.noFiniteList w d (stream u c) (offset δ F) W step L h

/-- Excludes the Q036 display in this representation. No initial
    R sorting or equality of the two annotations is required. -/
theorem noQ036 (u : Independent δ) (w : D P [] T s) (d : D P [] F (arr T T))
    (W : Nat → Term)
    (step : ∀ i, ∃ A Z Y, Head (W i) (frame () A Z (up (W (i+1))) Y))
    (L : List Term)
    (h : ∀ i, ∃ m, m ∈ L ∧ (∃ t, D P [T] m t) ∧ Observes m ∧ W i = m.inst (stage δ F i)) :
    False := by
  apply noFiniteObservers u w d W _ L h
  intro i
  obtain ⟨_,_,_,r⟩ := step i
  exact ⟨_,_,_,r,.inr ⟨_,.here,by intro y; cases y⟩⟩

end FrontierResearch.Packet.Family
