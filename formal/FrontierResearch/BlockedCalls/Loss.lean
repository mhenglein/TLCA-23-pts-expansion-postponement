import FrontierResearch.BlockedCalls.Book

namespace FrontierResearch.BlockedCalls
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Provenance WrappedCalls.Projection

/-- Keep the actual receiver and the whole redex in view, including
    steps on the left of a nonempty spine. -/
inductive AtSupply (L b Y : Tm S) : Tm S → Tm S → Prop
  | root : AtSupply L b Y (app (lam L b) (ident Y)) (b.inst (ident Y))
  | left {f g a : Tm S} : AtSupply L b Y f g → AtSupply L b Y (app f a) (app g a)

theorem AtSupply.consume (k : AtSupply L b Y m n) (h : Hit 0 b) :
    Consume m (ident Y) n := by
  induction k with
  | root => exact .root h.may
  | left _ ih => exact .left ih

/-- The first product of E cannot be transported to that of Y, even
    by arbitrary renaming of free variables on the E side. -/
def Different (E Y : Tm S) :=
  ∀ A B C F, Head E (pi A B) → Head Y (pi C F) →
    ∀ ρ, (pi A B).ren ρ ≠ pi C F

structure Split (P : Spec S) (Γ : List (Tm S)) (L b Y : Tm S) : Prop where
  typed : ∃ T, D P Γ (app (lam L b) (ident Y)) T
  trigger : Hit 0 b
  supplied : Book Y
  ready : Ready Y
  missing : ¬ Covered Y
  intact : Book (lam L b)
  lost : ¬ Book (b.inst (ident Y))

theorem Split.compare (g : Split P Γ L b Y) :
    ∃ D₀ E s, Head L (pi D₀ E) ∧ D P (D₀ :: Γ) E (sort s) ∧
      Conv D₀ Y ∧ Conv E (Y.ren Nat.succ) ∧ Covered E ∧ Different E Y := by
  obtain ⟨_,d⟩ := g.typed
  obtain ⟨e,_,t⟩ := receiver d
  obtain ⟨_,_,k,_,_,r⟩ := atBinder g.trigger t
  obtain ⟨x,y⟩ := piParts ((Conv.red k.red).symm.trans e)
  cases view d with
  | app f _ _ =>
    cases view f with
    | abs _ p _ =>
      obtain ⟨_,j⟩ := domain p
      obtain ⟨_,z⟩ := codomain (Subject.reduction j k.red)
      cases g.intact with
      | lam _ _ _ q =>
        have w := q g.trigger _ _ k _ _ r
        refine ⟨_,_,_,k,z,x,y,⟨_,_,r,w⟩,?_⟩
        intro A B C F a h ρ u
        rw [same a r rfl rfl] at u
        exact g.missing ⟨_,_,h,u ▸ w.ren (Subject.reduction z r.red) ρ⟩

/-- A head step on the way to the first product which loses the
    record at the actual substituted body. -/
def Loss (P : Spec S) (Γ : List (Tm S)) (Y m : Tm S) :=
  ∃ x z L b, Head m x ∧ AtSupply L b Y x z ∧ Ready z ∧ Book x ∧ ¬ Book z ∧ Split P Γ L b Y

theorem active (g : Loss P Γ Y m) : Active Y m := by
  obtain ⟨_,_,_,_,p,q,r,_,_,t⟩ := g
  exact ⟨t.ready,_,_,p,q.consume t.trigger,r⟩

private theorem rootLoss (d : D P Γ (app (lam L b) a) T)
    (h : Book (lam L b)) (k : Book a) (bad : ¬ Book (b.inst a)) :
    ∃ Y, a = ident Y ∧ Split P Γ L b Y := by
  cases view d with
  | app f arg _ =>
    cases view f with
    | abs body _ _ =>
      have t : Book b := by cases h with | lam _ v _ _ => exact v
      have g : Stored (single a) := by
        rintro (_|i) ρ
        · exact k.ren arg ρ
        · exact .var
      have no : ¬ Allowed (single a) b := fun w => bad (t.sub body g w)
      apply Classical.byContradiction
      intro w
      apply no
      rintro (_|i) Y e hit ρ
      · change a = ident Y at e
        subst a
        cases view arg with
        | abs _ p _ =>
          obtain ⟨_,y⟩ := domain p
          by_cases c : Covered Y
          · exact c.ren y ρ
          obtain ⟨l,_,_⟩ := receiver d
          obtain ⟨_,_,s,_,_,r⟩ := atBinder hit body
          have z := (piParts ((Conv.red s.red).symm.trans l)).2
          have q := (z.symm.trans (.red r.red)).join
          obtain ⟨_,m,u⟩ := q
          obtain ⟨_,_,rfl,_⟩ := u.pi_inv
          have bY := readySub (readyOf (WeakHead.standard m)) (single Y)
          rw [← inst,inst_ren_succ] at bY
          have pY : Book Y := by cases k with | lam v _ _ _ => exact v
          exact (w ⟨_,rfl,⟨⟨_,d⟩,hit,pY,bY,c,h,bad⟩⟩).elim
      · cases e

private theorem lostStep (p : WeakHead.Step m n) (d : D P Γ m T)
    (h : Book m) (bad : ¬ Book n) :
    ∃ Y L b, AtSupply L b Y m n ∧ Split P Γ L b Y := by
  induction p generalizing T with
  | root =>
    cases h with
    | app f a =>
      obtain ⟨_,rfl,g⟩ := rootLoss d f a bad
      exact ⟨_,_,_,.root,g⟩
  | left _ ih =>
    cases h with
    | app f a =>
      cases view d with
      | app u _ _ =>
        obtain ⟨_,_,_,k,g⟩ := ih u f (fun v => bad (.app v a))
        exact ⟨_,_,_,.left k,g⟩

private theorem find (k : Head m n) (r : Ready n) (d : D P Γ m T) (h : Book m)
    (bad : ¬ Book n) : ∃ Y, Loss P Γ Y m := by
  induction k with
  | nil => exact (bad h).elim
  | @cons m t n p q ih =>
    by_cases z : Book t
    · obtain ⟨_,_,_,_,_,g,e⟩ := ih r (Subject.reduction d p.red) z bad
      exact ⟨_,_,_,_,_,.cons p g,e⟩
    obtain ⟨_,_,_,u,v⟩ := lostStep p d h z
    obtain ⟨_,_,w⟩ := r
    exact ⟨_,_,_,_,_,.nil,u,⟨_,_,q.trans w⟩,h,z,v⟩

def Fails (m : Tm S) := Book m ∧ Ready m ∧ ¬ Covered m

theorem infiniteLoss (d : D P Γ m T) (g : Fails m) :
    ∃ W : Nat → Tm S, W 0 = m ∧ ∀ i, Loss P Γ (W (i+1)) (W i) := by
  apply Chain.infinite
  intro a
  induction a generalizing T with
  | intro m _ ih =>
    obtain ⟨h,⟨_,_,k⟩,bad⟩ := g
    obtain ⟨Y,p⟩ := find k ⟨_,_,.nil⟩ d h (fun s => bad ⟨_,_,k,s⟩)
    obtain ⟨_,_,_,_,y⟩ := Chain.sorted d (active p).need
    apply ih Y p y
    obtain ⟨_,_,_,_,_,_,_,_,_,w⟩ := p
    exact ⟨w.supplied,w.ready,w.missing⟩

end FrontierResearch.BlockedCalls
