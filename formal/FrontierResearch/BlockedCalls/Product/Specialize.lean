import FrontierResearch.BlockedCalls.Product.Prepare

namespace FrontierResearch.BlockedCalls.Product
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
open WrappedCalls.Projection WrappedCalls.Descent
open FrontierResearch.Loop (Term s arr)
open Delay (P)
open WrappedCalls.Checks (base)
variable {m n f g a b L X Y A B T U V Z : Term} {Γ : List Term}
  {σ τ : Nat → Term} {i : Nat}


private theorem piDom {V : Term} (e : Conv A X) : Conv (pi A V) (pi X V) := by
  obtain ⟨_,p,r⟩ := e.join
  exact (Conv.red (.pi p .refl)).trans (Conv.red (.pi r .refl)).symm

private theorem makeFamily (x : D P Γ X s) (f : D P Γ g (pi A B))
    (c : Conv A (self X)) : ∃ T, Prepared T ∧ Plain T ∧ D P Γ T (family X) ∧ Red T (lam A B) := by
  have r := sortOf f
  obtain ⟨_,t⟩ := domain r
  obtain ⟨_,u⟩ := codomain r
  obtain ⟨_,p,d,w⟩ := prepareType (abstractAt t u)
  obtain ⟨_,j⟩ := domain (sortOf (genFirst x))
  exact ⟨_,p.masked,(by intro Y e; cases e),
    .conv rfl (maskTyped d) j (piDom c),(unmask _).red.trans w⟩

private theorem familyAt (v : Red T (lam A B)) :
    Red (app (T.ren Nat.succ) (var 0)) B := by
  apply Red.trans (.app (v.ren Nat.succ) .refl)
  apply Red.trans .beta
  have q : (fun i => single (var 0 : Term) (under Nat.succ i)) = var := by
    funext i; cases i <;> rfl
  rw [inst,sub_ren,q,sub_id]
  exact .refl

private theorem coerce (x : D P Γ X s) (f : D P Γ g (pi A B))
    (c : Conv A (self X)) (t : D P Γ T (family X)) (v : Red T (lam A B)) :
    D P Γ g (takes X T) := by
  obtain ⟨_,j⟩ := domain (sortOf (genSecond x t))
  exact .conv rfl f j ((piDom c).trans (Conv.red (.pi .refl (familyAt v))).symm)

private theorem showTyped (k : D P Γ g (takes X T)) (d : D P Γ X s)
    (t : D P Γ T (family X)) :
    D P Γ (showCall g X (app T (mask (ident X)))) (takes X T) := by
  have i : D P Γ (ident X) (self X) := abstractAt d (.start d)
  have c := maskTyped i
  have l : D P Γ (app T (mask (ident X))) s := Has.app t c
  have q := Has.app k c
  change D P Γ _ ((app (T.ren Nat.succ) (var 0)).inst _) at q
  simp only [inst,sub,dropUp,single] at q
  have v := Has.app (abstractAt l (Has.wk k l)) q
  rwa [inst_ren_succ] at v

theorem specialize (d : D P Γ (app f (ident X)) U)
    (g₀ : D P Γ g (pi A B)) (i : D P Γ (ident X) A) (c : Conv (B.inst (ident X)) U)
    (x : D P Γ Y s) (r : Red Y X) (j : Prepared g) (v : Prepared Y) :
    ∃ T L, Prepared (emit g Y T L) ∧ D P Γ (emit g Y T L) U := by
  have a : Conv A (self Y) := (Provenance.identityType i).trans
    (Conv.red (.pi r (r.ren _))).symm
  obtain ⟨T,p,b,t,w⟩ := makeFamily x g₀ a
  have k := coerce x g₀ a t w
  have l := showTyped k x t
  have u := genTypedRun x t l
  have z : Red (app T (ident Y)) (B.inst (ident X)) :=
    .trans (.app w (.lam r .refl)) .beta
  have m := (Prepared.lam v (.var (i := 0))).masked
  have q : Prepared (app T (mask (ident Y))) := .app p m (by intro Z e; cases e)
  refine ⟨_,_,?_,.conv rfl u (sortOf d) ((Conv.red z).trans c)⟩
  exact .app (.app (.app .source v (atSort x)) p b)
    (.app (.lam q (j.ren _)) (.app j m (by intro Z e; cases e)) (by intro Z e; cases e))
    (by intro Z e; cases e)


/-- The construction uses the ordinary typing of the application.
    No assumption that the function has a constant result type. -/
theorem prepare (d : D P Γ m T) : ∃ n, Prepared n ∧ D P Γ n T ∧ Copy m n := by
  induction m generalizing Γ T with
  | var => exact ⟨_,.var,d,.var⟩
  | sort => exact ⟨_,.sort,d,.sort⟩
  | pi _ _ u v =>
    cases view d with
    | prod f a _ c =>
      obtain ⟨_,l,t,o⟩ := u f
      obtain ⟨_,r,h,p⟩ := v a
      exact ⟨_,.pi l r,.conv rfl (.prod t (underNew h t o.red) trivial) (sortOf d) c,.pi o p⟩
  | lam _ _ u v =>
    cases view d with
    | abs y k c =>
      obtain ⟨_,f⟩ := domain k
      obtain ⟨_,l,t,o⟩ := u f
      obtain ⟨_,r,h,p⟩ := v y
      exact ⟨_,.lam l r,.conv rfl (abstractAt t (underNew h t o.red)) (sortOf d)
        ((Conv.red (.pi o.red .refl)).trans c),.lam o p⟩
  | app f a u v =>
    cases view d with
    | app p q c =>
      obtain ⟨_,l,t,o⟩ := u p
      obtain ⟨_,r,h,b⟩ := v q
      by_cases w : ∃ X, a = ident X
      · obtain ⟨X,rfl⟩ := w
        cases b with
        | lam a z =>
          cases z
          cases r with
          | lam y _ =>
            cases view h with
            | abs _ k _ =>
              obtain ⟨_,x⟩ := domain k
              obtain ⟨_,_,g,j⟩ := specialize d t q c x a.red l y
              exact ⟨_,g,j,.supply o a⟩
      have n : Plain a := fun Y e => w ⟨Y,e⟩
      exact ⟨_,.app l r (b.plain n),.conv rfl (.app t h) (sortOf d)
        ((Conv.red (Root.arg _ b.red)).trans c),.app o b⟩

end FrontierResearch.BlockedCalls.Product
