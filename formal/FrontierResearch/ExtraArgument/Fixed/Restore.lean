import FrontierResearch.ExtraArgument.Fixed.Normal

/-! The only argument restriction concerns applications on the outer
    spine of a lambda body. It does not apply to every application. -/
namespace FrontierResearch.ExtraArgument.Fixed
open Tm Regular Uniqueness Repair
open PairWitness (up)
universe u
variable {I : Type u} {P : Spec I} {Γ : List (Tm I)} {s t : I} {i : Nat}
  {m n f a A B X Y : Tm I}

structure Prepared (P : Spec I) (Γ : List (Tm I)) : Prop where
  ok : Valid P .only Γ
  entry : ∀ {j Z}, Lookup Γ j Z → ∃ X s, Red Z X ∧ NF X ∧ R P Γ X (sort s)

theorem Prepared.push (h : Prepared P Γ) (x : R P Γ A (sort s)) (l : Red A X)
    (n : NF X) (y : R P Γ X (sort t)) : Prepared P (A :: Γ) := by
  refine ⟨h.ok.extend x, ?_⟩
  intro j Z v
  cases v with
  | zero => exact ⟨_,_,l.ren _,n.ren _,.wk y x⟩
  | succ g =>
    obtain ⟨_,_,d,w,z⟩ := h.entry g
    exact ⟨_,_,d.ren _,w.ren _,.wk z x⟩

theorem Prepared.extend (h : Prepared P Γ) (x : R P Γ A (sort s)) (n : NF A) :
    Prepared P (A :: Γ) :=
  h.push x .refl n x

/-- The application chain at the root of the term takes no lambda argument. -/
def Spine : Tm I → Prop
  | .app f a => Spine f ∧ NonLam a
  | _ => True

/-- Only lambda bodies must satisfy Spine. Products may have any
    permitted expression on both sides. -/
def Check : Tm I → Prop
  | .app f a | .pi f a => Check f ∧ Check a
  | .lam A b => Check A ∧ Check b ∧ Spine b
  | _ => True

private def Exact (P : Spec I) (Γ : List (Tm I)) (m T : Tm I) :=
  ∃ X, Red T X ∧ NF X ∧ R P Γ m X ∧
    ((∃ s, R P Γ X (sort s)) ∨ ∃ s, X = sort s)

private theorem forget (h : Exact P Γ m X) : Infer P Γ m X := by
  obtain ⟨_,d,_,v,_⟩ := h
  exact ⟨_,d,v⟩

private theorem atLiteral (h : R P Γ m (sort s)) (c : Conv (sort s) X) :
    Exact P Γ m X :=
  ⟨_,NF.sort.down c.symm,.sort,h,.inr ⟨_,rfl⟩⟩

private theorem asVar (h : Prepared P Γ) (l : Lookup Γ i X) (c : Conv X Y) :
    Exact P Γ (var i) Y := by
  obtain ⟨_,_,r,n,t⟩ := h.entry l
  exact ⟨_,n.down (c.symm.trans (.red r)),n,.reduce rfl (h.ok.vars l) r,.inl ⟨_,t⟩⟩

theorem applyAny (x : Infer P Γ f (pi A B)) (y : Infer P Γ a A)
    (c : Conv (B.inst a) X) : Infer P Γ (app f a) X := by
  obtain ⟨_,d,v⟩ := x
  obtain ⟨_,_,rfl,l,b⟩ := d.pi_inv
  obtain ⟨_,k,t⟩ := y
  obtain ⟨_,h,g⟩ := ((Conv.red l).symm.trans (.red k)).join
  obtain ⟨_,p,q⟩ := (c.symm.trans (.red (b.sub (single a)))).join
  exact ⟨_,p,.reduce rfl (.app (.reduce rfl v (.pi h .refl)) (.reduce rfl t g)) q⟩

private theorem applyExact (x : Exact P Γ f (pi A B)) (y : Infer P Γ a A)
    (c : Conv (B.inst a) X) (n : NF a) (l : NonLam a) : Exact P Γ (app f a) X := by
  obtain ⟨_,d,v,z,t⟩ := x
  obtain ⟨C,D,rfl,h,b⟩ := d.pi_inv
  cases v with
  | pi na nb =>
    rcases t with ⟨_,w⟩ | ⟨_,bad⟩
    · obtain ⟨_,g⟩ := codomain w
      obtain ⟨_,k,u⟩ := y
      have arg : R P Γ a C := .reduce rfl u (na.down ((Conv.red k).symm.trans (.red h)))
      have fix := nb.inst n l
      exact ⟨_,fix.down (c.symm.trans (.red (b.sub (single a)))),fix,
        .app z arg,.inl ⟨_,instantiate g arg⟩⟩
    · cases bad

private theorem abstract (a : R P Γ A (sort s)) (n : NF A) (b : Exact P (A :: Γ) m B)
    (k : D P (A :: Γ) B (sort t)) {w : I} (r : P.rule s t w) (c : Conv (pi A B) X) :
    Exact P Γ (lam A m) X := by
  obtain ⟨Y,l,g,h,tags⟩ := b
  have d := Subject.reduction k l
  have v : R P (A :: Γ) Y (sort t) := by
    rcases tags with ⟨_,u⟩ | ⟨_,rfl⟩
    · exact g.retype u d
    · cases view d with
      | ax e q => cases sortEq q; exact (valid h).sorts e
  have p := Has.prod a v r
  have f := NF.pi n g
  exact ⟨_, f.down (c.symm.trans (.red (.pi .refl l))), f, .abs h p, .inl ⟨_,p⟩⟩

private theorem build (h : NF m) (test : Check m) (v : Prepared P Γ) (d : D P Γ m X) :
    Infer P Γ m X ∧ (Spine m → Exact P Γ m X) := by
  induction h generalizing Γ X with
  | var =>
    cases view d with
    | varAt l c =>
      have r := asVar v l c
      exact ⟨forget r, fun _ => r⟩
  | sort =>
    cases view d with
    | ax a c =>
      have r := atLiteral (v.ok.sorts a) c
      exact ⟨forget r, fun _ => r⟩
  | pi a _ i j =>
    rw [Check] at test
    cases view d with
    | prod x y w c =>
      have p := exactSort (i test.1 v x).1
      have q := exactSort (j test.2 (v.extend p a) y).1
      have r := atLiteral (Has.prod p q w) c
      exact ⟨forget r, fun _ => r⟩
  | app _ a _ i j =>
    rw [Check] at test
    cases view d with
    | app x y c =>
      have f := i test.1 v x
      have g := (j test.2 v y).1
      refine ⟨applyAny f.1 g c, ?_⟩
      rw [Spine]
      exact fun h => applyExact (f.2 h.1) g c a h.2
  | lam a _ i j =>
    rw [Check] at test
    cases view d with
    | abs y p c =>
      cases view p with
      | prod x k w _ =>
        have l := exactSort (i test.1 v x).1
        have r := abstract l a ((j test.2.1 (v.extend l a) y).2 test.2.2) k w c
        exact ⟨forget r, fun _ => r⟩

theorem restore (h : NF m) (test : Check m) (v : Prepared P Γ) (d : D P Γ m X) :
    Infer P Γ m X := (build h test v d).1

end FrontierResearch.ExtraArgument.Fixed
