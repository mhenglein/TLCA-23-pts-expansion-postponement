import FrontierResearch.InertModel.World

namespace FrontierResearch.InertModel
open Tm Regular Root Spines RuleRoute FamilyRoute Uniqueness SortPaths
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {p q s : S}
  {A B X Y m T U : Tm S} {w : World P}

/-- Only a sort which is both active and a product result is forbidden. -/
def Output (P : Spec S) (s : S) := ∃ p q, P.rule p q s
def Safe (P : Spec S) (s : S) :=
  ∀ ⦃t⦄, Reach P s t → Active P t → ¬ Output P t

theorem safeOfInert (i : Inert P s) : Safe P s := fun _ r a => (i r a).elim

theorem Safe.parts (h : Safe P s) (r : P.rule p q s) : Safe P p ∧ Safe P q :=
  ⟨fun _ g => h ((show Reach P s p from ⟨_, .dom .nil r⟩).trans g),
   fun _ g => h ((show Reach P s q from ⟨_, .cod .nil r⟩).trans g)⟩

/-- Request a head lambda. Any response types a lambda at a product
    which is also a reduct of the given type. No typing of m is needed. -/
theorem stuckOfNoOutput (a : D P Γ T (sort s)) (h : ¬ Output P s)
    (g : Handles P Γ m T) : Stuck m := by
  intro _ _ r
  obtain ⟨_,_,v,u,k⟩ := g r
  obtain ⟨_,_,rfl,_⟩ := fromLam v
  obtain ⟨_,_,z,_⟩ := Repair.generation k
  obtain ⟨_,_,rfl,_⟩ := z.pi_inv
  cases view (Subject.reduction a u) with
  | prod _ _ rule e =>
    cases sortEq e
    exact h ⟨_,_,rule⟩

/-- At non-result sorts every candidate supplied by the environment
    must accept all handling subjects, even at an application reduct. -/
theorem fullAtLeaf (a : D P w.src T (sort s)) (h : ¬ Output P s) :
    Member P w.env w.tgt m T ↔ Handles P w.tgt m (T.sub (raw w.env)) :=
  ⟨fun g => g.handle w.sound, fun g =>
    Member.neutral w.sound (stuckOfNoOutput (transport a w.typed) h g) g⟩

/-- Expand product membership using a world shifted only on the actual side. -/
theorem memberProduct {f : Tm S} :
    Member P w.env w.tgt f (pi A B) ↔
    Handles P w.tgt f ((pi A B).sub (raw w.env)) ∧
    ∀ {Ξ τ} (r : Future P w.tgt Ξ τ) (v : Value S), Candidate P v →
      D P Ξ v.tm (A.sub (raw (shift w r).env)) →
      Member P (shift w r).env Ξ v.tm A →
      Member P (add (shift w r).env v) Ξ (app (f.ren τ) v.tm) B := by
  simp only [Member, eval, renId, Function.comp_id, shift, after, ren_sub]
  <;> rfl

theorem compareReduct (a : D P w.src T (sort s)) (h : Safe P s) (r : Red T U) :
    Member P w.env w.tgt m T ↔ Member P w.env w.tgt m U := by
  induction T generalizing s U w m with
  | var i => cases (BareResult.Bare.var (i := i)).fixed r; rfl
  | sort => cases r.fromSort; rfl
  | lam => exact (noLambda a).elim
  | app =>
    have o := h (Reach.refl _ _) (active a)
    rw [fullAtLeaf a o, fullAtLeaf (Subject.reduction a r) o]
    have e : Conv _ _ := Conv.red (r.sub (raw w.env))
    exact ⟨fun g => changeH g e, fun g => changeH g e.symm⟩
  | pi A B i j =>
    obtain ⟨X,Y,rfl,ax,by'⟩ := r.pi_inv
    cases view a with
    | prod d b rule e =>
      cases sortEq e
      obtain ⟨l,k⟩ := h.parts rule
      rw [memberProduct, memberProduct]
      have c := convSub (Conv.red r) (raw w.env)
      apply and_congr
      · exact ⟨fun g => changeH g c, fun g => changeH g c.symm⟩
      constructor
      · intro g Ξ τ u v z t vX
        let wt := shift w u
        have tA : D P Ξ v.tm (A.sub (raw wt.env)) :=
          .conv rfl t (transport d wt.typed) (convSub (Conv.red ax).symm _)
        have vA := (i (w := wt) d l ax (m := v.tm)).mpr vX
        exact (j (w := bind wt d tA z) b k by' (m := app (m.ren τ) v.tm)).mp
          (g u v z tA vA)
      · intro g Ξ τ u v z t vA
        let wt := shift w u
        have tX : D P Ξ v.tm (X.sub (raw wt.env)) :=
          .conv rfl t (transport (Subject.reduction d ax) wt.typed) (convSub (.red ax) _)
        have vX := (i (w := wt) d l ax (m := v.tm)).mp vA
        exact (j (w := bind wt d t z) b k by' (m := app (m.ren τ) v.tm)).mpr
          (g u v z tX vX)

/-- A representative in the larger region need not be normal. -/
def SafeRep (P : Spec S) (Γ : List (Tm S)) (T X : Tm S) :=
  Conv T X ∧ ∃ s, D P Γ X (sort s) ∧ Safe P s

theorem Cold.safe (h : Cold P Γ T X) : SafeRep P Γ T X := by
  obtain ⟨c,_,d,i⟩ := h
  exact ⟨c,_,d,safeOfInert i⟩

theorem SafeRep.change (h : SafeRep P Γ T X) (c : Conv T U) : SafeRep P Γ U X :=
  ⟨c.symm.trans h.1, h.2⟩

theorem SafeRep.move {ρ τ} {v : World P} (h : SafeRep P w.src T X) (l : Later w v ρ τ) :
    SafeRep P v.src (T.ren ρ) (X.ren ρ) := by
  obtain ⟨c,s,d,i⟩ := h
  exact ⟨convRen c ρ, s, l.abs d, i⟩

theorem SafeRep.agree (h : SafeRep P w.src T X) (k : SafeRep P w.src T Y) :
    Member P w.env w.tgt m X ↔ Member P w.env w.tgt m Y := by
  obtain ⟨c,_,d,i⟩ := h
  obtain ⟨e,_,f,j⟩ := k
  obtain ⟨_,r,t⟩ := (c.symm.trans e).join
  exact (compareReduct d i r).trans (compareReduct f j t).symm

theorem SafeRep.parts (h : SafeRep P Γ (pi A B) T) :
    ∃ X Y, SafeRep P Γ (pi A B) (pi X Y) ∧ SafeRep P Γ A X ∧ SafeRep P (X :: Γ) B Y := by
  obtain ⟨c,s,d,i⟩ := h
  obtain ⟨_,u,v⟩ := c.join
  obtain ⟨X,Y,rfl,r,t⟩ := u.pi_inv
  have f := Subject.reduction d v
  refine ⟨X,Y,⟨.red u,s,f,i⟩,?_⟩
  cases view f with
  | prod l k z a =>
    cases sortEq a
    exact ⟨⟨.red r,_,l,(i.parts z).1⟩,⟨.red t,_,k,(i.parts z).2⟩⟩

theorem SafeRep.inst {a} (h : SafeRep P (X :: Γ) B Y) (d : D P Γ a X) :
    SafeRep P Γ (B.inst a) (Y.inst a) := by
  obtain ⟨c,_,u,v⟩ := h
  exact ⟨convSub c (single a),_,instantiate u d,v⟩

end FrontierResearch.InertModel
