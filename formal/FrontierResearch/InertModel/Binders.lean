import FrontierResearch.InertModel.Env

namespace FrontierResearch.InertModel
open Tm Regular Root Spines
universe u
variable {S : Type u} {P : Spec S} {s t u : S} {K : Class P}
  {Γ Δ : List (Tm S)} {σ : Nat → Tm S} {ρ τ : Nat → Nat}
  {T A B X Y f b a : Tm S} {w r : World P}

theorem formation (k : Model K) (d : D P Γ A (sort s))
    (ga : Good K Γ A (sort s)) (gB : Good K (A :: Γ) B (sort t))
    (rule : P.rule s t u) : Good K Γ (pi A B) (sort u) := by
  intro w σ e
  refine k.sort _ _ ?_
  intro W r
  obtain ⟨_,_,rfl,l,q⟩ := Red.pi_inv (A := (A.sub σ).sub (raw w.env))
    (B := (B.sub (lift σ)).sub (lift (raw w.env))) r
  obtain ⟨X,p,h⟩ := atSort k ga e l
  obtain ⟨x,f,u,v⟩ := e.up k d (l.trans p) h
  rw [← v] at q
  obtain ⟨_,z,j⟩ := atSort k gB f q
  rw [u] at j
  exact ⟨_,_,.pi p z,.refl,.prod h j rule⟩

/-- For a request under a lambda we may have to reduce the actual
    annotation before extending. The body and both formation proofs
    use the same abstract extension. -/
theorem emptyLam (k : Model K) (d : D P Γ A (sort s))
    (ga : Good K Γ A (sort s)) (gB : Good K (A :: Γ) B (sort t))
    (rule : P.rule s t u) (gb : Good K (A :: Γ) b B) (e : Env K Γ w σ) :
    Handles P w.tgt (((lam A b).sub σ).sub (raw w.env))
      (((pi A B).sub σ).sub (raw w.env)) := by
  intro W r
  obtain ⟨_,_,rfl,l,q⟩ := fromLam (A := (A.sub σ).sub (raw w.env))
    (b := (b.sub (lift σ)).sub (lift (raw w.env))) r
  obtain ⟨X,p,h⟩ := atSort k ga e l
  obtain ⟨x,f,u,v⟩ := e.up k d (l.trans p) h
  rw [← v] at q
  obtain ⟨_,_,y,j,z⟩ := k.handles (gb f) q
  obtain ⟨_,r1,a⟩ := atSort k gB f j
  rw [u] at z a
  rw [v] at j
  exact ⟨_,_,.lam p y,.pi (l.trans p) (j.trans r1),
    .abs (.reduce rfl z r1) (.prod h a rule)⟩

/-- An argument is supplied in an abstract future. Its actual image
    can be any term, including a lambda. -/
theorem lambdaCall (k : Model K) (gb : Good K (A :: Γ) b B) (e : Env K Γ w σ) :
    Applies K w (((lam A b).sub σ).sub (raw w.env)) (A.sub σ) (B.sub (lift σ)) := by
  intro r ρ τ l a d h
  have z := e.move k l
  rw [ren_sub] at d h
  have u := gb (z.give d h)
  rw [giveSub, giveSub, sub_inst] at u
  rw [← l.rawEq, ren_sub]
  have y : (B.sub (lift σ)).ren (under ρ) = B.sub (lift (fun i => (σ i).ren ρ)) := by
    rw [ren_sub]
    apply congrArg (fun g => B.sub g)
    funext i
    cases i with
    | zero => rfl
    | succ i => simp only [lift,ren_ren]; rfl
  rw [y]
  exact k.change u (.symm (.red .beta)) (.red .refl)

theorem abstraction {v : S} (k : Model K) (p : D P Γ (pi A B) (sort v))
    (d : D P Γ A (sort s)) (ga : Good K Γ A (sort s))
    (gB : Good K (A :: Γ) B (sort t)) (rule : P.rule s t u)
    (gb : Good K (A :: Γ) b B) : Good K Γ (lam A b) (pi A B) := by
  intro w σ e
  exact k.product (A := A.sub σ) (B := B.sub (lift σ)) (transport p e.typed)
    (emptyLam k d ga gB rule gb e) (lambdaCall k gb e)

theorem application (k : Model K) (df : D P Γ f (pi A B))
    (da : D P Γ a A) (gf : Good K Γ f (pi A B)) (ga : Good K Γ a A) :
    Good K Γ (app f a) (B.inst a) := by
  rcases regular df with ⟨_,h⟩ | ⟨_,h⟩
  · cases h
  intro w σ e
  rw [sub_inst]
  exact k.apply (A := A.sub σ) (B := B.sub (lift σ)) (transport h e.typed)
    (transport da e.typed) (gf e) (ga e)

end FrontierResearch.InertModel
