import FrontierResearch.InertModel.Intro
import FrontierResearch.FreshSpine

namespace FrontierResearch.InertModel
open Tm Regular Root Spines
universe u
variable {S : Type u} {P : Spec S} {s : S} {K : Class P}
  {Γ Δ : List (Tm S)} {σ : Nat → Tm S} {ρ τ : Nat → Nat}
  {T A B X Y f m a : Tm S} {w r : World P}

/-- Images of the variables in a proof must be admissible. The
    arbitrary interpretations in the world have a different role. -/
structure Env (K : Class P) (Γ : List (Tm S)) (w : World P) (σ : Nat → Tm S) : Prop where
  typed : MapTo P .ordinary Γ w.src σ
  vars : ∀ {i A}, Lookup Γ i A → K ⟨w,(σ i).sub (raw w.env),A.sub σ⟩

theorem Env.move (k : Model K) (e : Env K Γ w σ) (l : Later w r ρ τ) :
    Env K Γ r (fun i => (σ i).ren ρ) where
  typed := ⟨r.source,by
    intro i T h
    rw [← ren_sub]
    exact l.abs (e.typed.vars h)⟩
  vars h := by
    rw [l.rawEq, ← ren_sub]
    exact k.move (e.vars h) l

def give (σ : Nat → Tm S) (a : Tm S) := fun i => (lift σ i).inst a

theorem giveSub (b a : Tm S) (σ : Nat → Tm S) :
    b.sub (give σ a) = (b.sub (lift σ)).inst a := by
  rw [inst,sub_sub]; rfl

theorem Env.give (e : Env K Γ w σ) (d : D P w.src a (A.sub σ))
    (u : K ⟨w,a.sub (raw w.env),A.sub σ⟩) :
    Env K (A :: Γ) w (InertModel.give σ a) where
  typed := ⟨w.source,by
    intro i T h
    cases h with
    | zero => rw [giveSub, sub_ren_succ, inst_ren_succ]; exact d
    | succ h =>
      rw [giveSub, sub_ren_succ, inst_ren_succ]
      simp only [InertModel.give,lift,inst_ren_succ]
      exact e.typed.vars h⟩
  vars h := by
    cases h with
    | zero => rw [giveSub, sub_ren_succ, inst_ren_succ]; exact u
    | succ h =>
      rw [giveSub, sub_ren_succ, inst_ren_succ]
      simp only [InertModel.give,lift,inst_ren_succ]
      exact e.vars h

theorem varMember (k : Model K) {i : Nat} (a : D P w.src (var i) A)
    (v : R P w.tgt (var i) X) (p : Red (A.sub (raw w.env)) X) : K ⟨w,var i,A⟩ := by
  refine k.neutral (legal a) (FreshSpine.variableStuck i) ?_
  intro u r
  cases FreshSpine.variableOnly r
  exact ⟨_,_,.refl,p,v⟩

/-- When a domain is reduced, the new actual declaration uses the
    reduced term. Its abstract declaration is unchanged. -/
theorem Env.up (k : Model K) (e : Env K Γ w σ) (h : D P Γ A (sort s))
    (p : Red ((A.sub σ).sub (raw w.env)) X) (v : R P w.tgt X (sort s)) :
    ∃ r : World P, Env K (A :: Γ) r (lift σ) ∧ r.tgt = X :: w.tgt ∧
      raw r.env = lift (raw w.env) := by
  have ap := transport h e.typed
  have t : Future P w.tgt (X :: w.tgt) Nat.succ :=
    ⟨w.ok.extend v,fun h => .wk h (Subject.sound v),fun h => .wk h v⟩
  let u := shift w t
  have a : D P u.src (A.sub σ) (sort s) := ap
  have d : D P u.tgt (var 0) ((A.sub σ).sub (raw u.env)) := by
    have l : (A.sub σ).sub (raw u.env) = ((A.sub σ).sub (raw w.env)).ren Nat.succ :=
      (ren_sub _ _ _).symm
    rw [l]
    exact .conv rfl (.start (Subject.sound v)) (t.ordinary (transport ap w.typed))
      (.symm (.red (p.ren Nat.succ)))
  let r := bind u a d (fullOK P (var 0))
  have z : Later w r Nat.succ Nat.succ := (shiftLater t).trans (bindLater a d (fullOK P (var 0)))
  have eq : raw r.env = lift (raw w.env) := by funext i; cases i <;> rfl
  refine ⟨r,⟨extend e.typed ap,?_⟩,rfl,eq⟩
  intro i T l
  cases l with
  | zero =>
    rw [sub_ren_succ]
    have src : D P r.src (var 0) ((A.sub σ).ren Nat.succ) := .start ap
    have p1 : Red (((A.sub σ).ren Nat.succ).sub (raw r.env)) (X.ren Nat.succ) := by
      rw [eq,sub_ren_succ]
      exact p.ren Nat.succ
    exact varMember k src (.start v) p1
  | succ l =>
    rw [sub_ren_succ]
    simp only [lift, z.rawEq]
    exact k.move (e.vars l) z

theorem identity (k : Model K) (v : Valid P .only Γ) : Env K Γ (base v) var where
  typed := ⟨(base v).source,by
    intro i T h; rw [sub_id]; exact Subject.sound (v.vars h)⟩
  vars h := by
    rw [sub_id]
    refine varMember (w := base v) k (Subject.sound (v.vars h)) (v.vars h) ?_
    change Red (Tm.sub var _) _
    rw [sub_id]
    exact .refl

def Good (K : Class P) (Γ : List (Tm S)) (m T : Tm S) :=
  ∀ ⦃w σ⦄, Env K Γ w σ → K ⟨w,(m.sub σ).sub (raw w.env),T.sub σ⟩

theorem atSort (k : Model K) (g : Good K Γ m (sort s)) (e : Env K Γ w σ)
    (p : Red ((m.sub σ).sub (raw w.env)) T) :
    ∃ V, Red T V ∧ R P w.tgt V (sort s) := by
  obtain ⟨_,_,r,q,d⟩ := k.handles (g e) p
  change Red (sort s) _ at q
  cases q.fromSort
  exact ⟨_,r,d⟩

end FrontierResearch.InertModel
