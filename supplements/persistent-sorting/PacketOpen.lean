import Packet

/-! A product with no typable product tail can already be detected
    in a finite open iteration. There is no assumption on the number
    of steps spent inside one unfolding. -/
namespace FrontierResearch.Packet
open Tm HeadFrame Regular TwinStream
open HeadCall (CanType Recover)
universe u
variable {S : Type u} {P : Spec S} {s q : S} {Γ : List (Tm S)}
  {m t w x y z A B F a b f : Tm S} {σ : Nat → Tm S}

def HasProduct (P : Spec S) (Γ : List (Tm S)) (m : Tm S) :=
  ∃ X Y, Red m (pi X Y) ∧ CanType P Γ (pi X Y)

def OpenLoss (P : Spec S) (Γ : List (Tm S)) (m : Tm S) :=
  Ready m ∧ ¬ HasProduct P Γ m

theorem moreSteps (c : Independent F) (g : Stream F σ) (i n : Nat) :
    Red (σ i) ((iter F n).inst (σ (i+n))) := by
  induction n generalizing i with
  | zero => exact .refl
  | succ n h =>
    rw [iter,inst,sub,c _,← inst,show i+(n+1) = i+1+n by omega]
    exact (g i).head.red.trans (.app .refl (h (i+1)))

theorem actual (c : Independent F) (g : Stream F σ) (d : D P [A] m t) (n : Nat) :
    Red (m.inst (σ 0)) ((m.sub (cut F n)).inst (σ n)) := by
  have e : m.sub (cut F n) = m.inst (iter F n) := by
    apply NormalTelescope.scope d
    intro i h
    have : i = 0 := by simp at h; exact h
    cases this
    rfl
  rw [e,inst,inst,inst,sub_sub]
  have u := moreSteps c g 0 n
  rw [Nat.zero_add] at u
  have q := Root.arg m u
  have j : m.sub (fun k => (single (iter F n) k).sub (single (σ n))) =
      m.inst ((iter F n).inst (σ n)) := by
    apply NormalTelescope.scope d
    intro i h
    have : i = 0 := by simp at h; exact h
    cases this
    rfl
  rw [j]
  exact q

theorem lifts (h : HasProduct P [A] m) (d : R P [] a A) :
    HasProduct P [] (m.inst a) := by
  obtain ⟨_,_,l,_,y⟩ := h
  exact ⟨_,_,l.sub (single a),_,instantiate y d⟩

/-- Each sufficiently deep open cut is productive. No separation
    or shape condition on the successive states is required. -/
theorem visible (c : Independent F) (g : Stream F σ)
    (d : D P [A] m t) (k : Ready (m.inst (σ 0))) :
    ∃ n, ∀ i, n ≤ i → Ready (m.sub (cut F i)) := by
  have eq : m.inst (σ 0) = m.sub σ := by
    apply NormalTelescope.scope d
    intro i h
    have : i = 0 := by simp at h; exact h
    cases this
    rfl
  rw [eq] at k
  obtain ⟨_,_,h⟩ := k
  obtain ⟨x,y,n,u⟩ := reify c g h
  exact ⟨n,fun i r => ⟨_,_,u _ (fun j l => finite F i j (by omega))⟩⟩

theorem reflectLoss (c : Independent F) (g : Stream F σ) (d : D P [A] m t)
    (w : OpenLoss P [] (m.inst (σ 0))) :
    ∃ n, ∀ i, n ≤ i → (∃ a, Red (σ i) a ∧ R P [] a A) →
      OpenLoss P [A] (m.sub (cut F i)) := by
  obtain ⟨n,l⟩ := visible c g d w.1
  refine ⟨n,?_⟩
  rintro i k ⟨a,h,y⟩
  refine ⟨l i k,?_⟩
  intro p
  obtain ⟨X,Y,z,r⟩ := lifts p y
  exact w.2 ⟨_,_,(actual c g d i).trans ((Root.arg _ h).trans z),r⟩

theorem closure (c : Independent F) (g : Stream F σ) (d : D P [A] m t)
    (v : Ready (m.inst (σ 0)))
    (ok : ∀ n, ∃ i, n ≤ i ∧ (∃ a, Red (σ i) a ∧ R P [] a A) ∧
      (Ready (m.sub (cut F i)) → HasProduct P [A] (m.sub (cut F i)))) :
    HasProduct P [] (m.inst (σ 0)) := by
  apply Classical.byContradiction
  intro u
  obtain ⟨n,k⟩ := reflectLoss c g d ⟨v,u⟩
  obtain ⟨i,l,s,h⟩ := ok n
  have t := k _ l s
  exact t.2 (h t.1)

/-- At a first exposed independent product, even a single product
    assignment recovered farther down suffices to read the return. -/
theorem readBox (w : R P Γ m (sort s))
    (p : Head m (PairWitness.box s x)) (u : HasProduct P Γ m) : Recover P Γ x := by
  obtain ⟨_,_,k,_,d⟩ := u
  obtain ⟨_,_,e,_,l⟩ := (p.factor k).pi_inv
  cases e
  obtain ⟨_,y⟩ := codomain d
  exact ContextForce.drop (valid w) ⟨_,l,_,y⟩

/-- A closed failure with a root step to a product would already
    propagate to finite ordinary open iterates at all these indices. -/
theorem openFailure (w : D P [] A (sort q)) (f : D P [] F (pi A (A.ren Nat.succ)))
    (g : Stream F σ) (d : D P [A] m (sort s))
    (t : R P [] (m.inst (σ 0)) (sort s))
    (p : Head (m.inst (σ 0)) (PairWitness.box s x))
    (u : ¬ Recover P [] x) :
    ∃ n, ∀ i, n ≤ i → (∃ a, Red (σ i) a ∧ R P [] a A) →
      D P [A] (m.sub (cut F i)) (sort s) ∧ OpenLoss P [A] (m.sub (cut F i)) := by
  have c : Independent F := fun τ =>
    (NormalTelescope.scope f τ var (by intro i h; cases h)).trans (sub_id _)
  obtain ⟨n,k⟩ := reflectLoss c g d ⟨⟨_,_,p⟩,fun h => u (readBox t p h)⟩
  exact ⟨n,fun i l r => ⟨cutType w f d i,k i l r⟩⟩

end FrontierResearch.Packet
