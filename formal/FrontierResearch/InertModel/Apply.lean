import FrontierResearch.InertModel.Relation

namespace FrontierResearch.InertModel
open Tm Regular Root Spines RuleRoute FamilyRoute Uniqueness
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {s : S} {K : Class P}
  {T A B X Y f a : Tm S} {w r : World P}

theorem Cold.parts (h : Cold P Γ (pi A B) T) :
    ∃ X Y, T = pi X Y ∧ Cold P Γ A X ∧ Cold P (X :: Γ) B Y := by
  obtain ⟨X,Y,rfl,r,t⟩ := h.down.pi_inv
  obtain ⟨s,d,i⟩ := h.2
  cases view d with
  | prod u v z c =>
    cases sortEq c
    exact ⟨_,_,rfl,⟨.red r,_,u,fun _ a => i ((show Reach P _ _ from ⟨_, .dom .nil z⟩).trans a)⟩,
      ⟨.red t,_,v,fun _ a => i ((show Reach P _ _ from ⟨_, .cod .nil z⟩).trans a)⟩⟩

theorem Cold.inst (h : Cold P (X :: Γ) B Y) (d : D P Γ a X) :
    Cold P Γ (B.inst a) (Y.inst a) := by
  obtain ⟨c,_,u,v⟩ := h
  exact ⟨convSub c (single a),_,instantiate u d,v⟩

theorem appLegal (h : D P w.src (pi A B) (sort s)) (d : D P w.src a A) :
    Legal w (B.inst a) := by
  obtain ⟨_,b⟩ := codomain h
  exact .inl ⟨_,_,.red .refl, instantiate b d⟩

/-- An application from abstract syntax is admissible at every product.
    Only in the last branch is an external Call needed. -/
theorem Model.apply (k : Model K) (p : D P w.src (pi A B) (sort s))
    (d : D P w.src a A) (g : K ⟨w,f,pi A B⟩) (u : K ⟨w,a.sub (raw w.env),A⟩) :
    K ⟨w,app f (a.sub (raw w.env)),B.inst a⟩ := by
  by_cases h : ∃ T, SafeRep P w.src (pi A B) T
  · obtain ⟨T,b⟩ := h
    obtain ⟨X,Y,pair,x,y⟩ := b.parts
    obtain ⟨_,v,_⟩ := x.2
    have a1 := Has.conv rfl d v x.1
    refine (k.atSafeRep (y.inst a1)).mpr ?_
    exact Member.apply w.ok w.sound ((k.atSafeRep pair).mp g)
      (transport a1 w.typed) ((k.atSafeRep x).mp u)
  by_cases l : Stuck f
  · obtain ⟨n,y⟩ := neutralStep l (k.handles g) (k.handles u)
    refine k.neutral (appLegal p d) n ?_
    rw [sub_inst]
    exact @y
  have e : ∀ T, ¬ SafeRep P w.src ((pi A B).ren id) T := by
    rw [renId]; exact fun T v => h ⟨T,v⟩
  exact (k.mp g).2 (.mk (Later.refl w) e (.red (by rw [renId]; exact .refl)) l
    (.red (by rw [renId]; exact .refl)) p d) u

/-- The premise to show at a lambda, in addition to handling the
    empty test. Actual values may be realized by fresh abstract names. -/
def Applies (K : Class P) (w : World P) (f A B : Tm S) :=
  ∀ ⦃r ρ τ⦄, Later w r ρ τ → ∀ ⦃a⦄, D P r.src a (A.ren ρ) →
    K ⟨r,a.sub (raw r.env),A.ren ρ⟩ →
    K ⟨r,app (f.ren τ) (a.sub (raw r.env)),(B.ren (under ρ)).inst a⟩

theorem Applies.move (g : Applies K w f A B) {ρ τ} (l : Later w r ρ τ) :
    Applies K r (f.ren τ) (A.ren ρ) (B.ren (under ρ)) := by
  intro x κ η u d y a
  have h : (fun i => under κ (under ρ i)) = under (κ ∘ ρ) := by
    funext i; cases i <;> rfl
  simp only [ren_ren,h] at y a ⊢
  exact g (l.trans u) y a

theorem fresh (B : Tm S) : (B.ren (under Nat.succ)).inst (var 0) = B := by
  rw [Tm.inst, sub_ren]
  have w : (fun i => single (var 0 : Tm S) (under Nat.succ i)) = var := by
    funext i; cases i <;> rfl
  rw [w, sub_id]

/-- The supplied term need not be the image of any old abstract term.
    Extend the source, leaving the target unchanged. -/
theorem realizeSafe (k : Model K) (p : D P w.src A (sort s)) (g : Applies K w f A B)
    (x : SafeRep P w.src A X) (y : SafeRep P (X :: w.src) B Y)
    (v : Value S) (c : Candidate P v) (d : D P w.tgt v.tm (X.sub (raw w.env)))
    (m : Member P w.env w.tgt v.tm X) :
    Member P (add w.env v) w.tgt (app f v.tm) Y := by
  obtain ⟨_,a,_⟩ := x.2
  let r := bind w a d c
  have l : Later w r Nat.succ id := bindLater a d c
  have i : D P r.src (var 0) (A.ren Nat.succ) :=
    .conv rfl (.start a) (.wk p a) (convRen x.1.symm _)
  have t : K ⟨r,v.tm,A.ren Nat.succ⟩ := by
    refine (k.atSafeRep (x.move l)).mpr ?_
    rw [Member, l.evalEq, Value.once]
    exact m
  have j := g l i t
  rw [renId, fresh] at j
  have u : SafeRep P r.src B Y := y
  exact (k.atSafeRep u).mp j

theorem realize (k : Model K) (p : D P w.src A (sort s)) (g : Applies K w f A B)
    (x : Cold P w.src A X) (y : Cold P (X :: w.src) B Y)
    (v : Value S) (c : Candidate P v) (d : D P w.tgt v.tm (X.sub (raw w.env)))
    (m : Member P w.env w.tgt v.tm X) :
    Member P (add w.env v) w.tgt (app f v.tm) Y :=
  realizeSafe k p g x.safe y.safe v c d m

end FrontierResearch.InertModel
