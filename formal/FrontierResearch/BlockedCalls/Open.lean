import FrontierResearch.BlockedCalls.Checks

namespace FrontierResearch.BlockedCalls
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Provenance

/-- Retain the mismatch after the actual weakening. This version
    reflects even through substitutions that identify free variables. -/
def Skew (Y m : Tm S) :=
  Ready Y ∧ ∃ x z L b D E A B, Head m x ∧ AtSupply L b Y x z ∧ Ready z ∧
    Hit 0 b ∧ Head L (pi D E) ∧ Head E (pi A B) ∧
    ¬ Head (Y.ren Nat.succ) (pi A B)

theorem skew (h : Mismatch Y m) : Skew Y m := by
  obtain ⟨v,x,z,L,b,D,E,p,u,w,t,r,⟨A,B,k⟩,q⟩ := h
  refine ⟨v,x,z,L,b,D,E,A,B,p,u,w,t,r,k,?_⟩
  intro j
  obtain ⟨_,_,a⟩ := v
  have e := congrArg (Tm.ren Nat.pred) (same j (a.ren Nat.succ) rfl rfl)
  rw [ren_ren] at e
  exact q _ _ _ _ k a Nat.pred (e.trans (Spines.renId _))

theorem Skew.active (h : Skew Y m) : Active Y m := by
  obtain ⟨v,_,_,_,_,_,_,_,_,p,k,w,t,_⟩ := h
  exact ⟨v,_,_,p,k.consume t,w⟩

theorem stepUnique {x : Tm S} (h : WeakHead.Step m n) (r : WeakHead.Step m x) :
    n = x := by
  induction h generalizing x with
  | root => cases r with | root => rfl | left j => cases j
  | left _ ih =>
    cases r with
    | root => contradiction
    | left e => rw [ih e]

private theorem peelPath {x z : Tm S} (k : Head m (pi A B))
    (p : Head (m.sub σ) x) (q : WeakHead.Step x z) :
    ∃ u v, Head m u ∧ WeakHead.Step u v ∧ Ready v ∧ u.sub σ = x ∧ v.sub σ = z := by
  generalize eq : pi A B = t at k
  induction k with
  | nil =>
    subst_vars
    cases p with
    | nil => cases q
    | cons j _ => cases j
  | @cons m n t e k ih =>
    obtain ⟨a,h⟩ := argument e
    have s := (h.map σ).step
    cases p with
    | nil =>
      subst t
      exact ⟨_,_,.nil,e,⟨_,_,k⟩,rfl,stepUnique s q⟩
    | cons j p =>
      cases stepUnique s j
      obtain ⟨_,_,w,d⟩ := ih p eq
      exact ⟨_,_,.cons e w,d⟩

private theorem supplyInv {L' b' : Tm S} (w : AtSupply L' b' Y (m.sub σ) (n.sub σ))
    (p : WeakHead.Step m n) :
    ∃ L b a, L.sub σ = L' ∧ b.sub (lift σ) = b' ∧ a.sub σ = ident Y ∧
      (∀ {X}, a = ident X → AtSupply L b X m n) ∧
      (∀ {P : Spec S} {Γ T}, D P Γ m T → ∃ U, D P Γ (app (lam L b) a) U) := by
  induction p with
  | @root L b a =>
    rw [sub_inst] at w
    change AtSupply L' b' Y (app (lam (L.sub σ) (b.sub (lift σ))) (a.sub σ)) _ at w
    generalize r : a.sub σ = x at w
    generalize d : L.sub σ = M at w
    generalize e : b.sub (lift σ) = t at w
    generalize dw : t.inst x = R at w
    cases w with
    | root => exact ⟨L,b,a,d,e,r,fun h => by subst a; exact .root,fun g => ⟨_,g⟩⟩
    | left h => cases h
  | @left f g a k ih =>
    change AtSupply L' b' Y (app (f.sub σ) (a.sub σ)) (app (g.sub σ) (a.sub σ)) at w
    generalize da : a.sub σ = Z at w
    generalize df : f.sub σ = F at w
    generalize dg : g.sub σ = G at w
    generalize dw : app G Z = R at w
    cases w with
    | root =>
      cases k <;> cases df
    | left t =>
      cases dw
      subst F G Z
      obtain ⟨_,_,_,h,i,j,r,s⟩ := ih t
      refine ⟨_,_,_,h,i,j,fun e => .left (r e),?_⟩
      intro P Γ T d
      cases view d with | app g _ _ => exact s g

private theorem needed (c : Conv L (pi D₀ E)) (r : Ready E) : Double L := by
  obtain ⟨_,d,f⟩ := c.join
  obtain ⟨_,_,rfl,_⟩ := f.pi_inv
  obtain ⟨_,_,t⟩ := readyOf (WeakHead.standard d)
  obtain ⟨_,_,p⟩ := r
  obtain ⟨_,q,h⟩ := ((piParts ((Conv.red t.red).symm.trans c)).2.trans (.red p.red)).join
  obtain ⟨_,_,rfl,_⟩ := h.pi_inv
  exact ⟨_,_,t,readyOf (WeakHead.standard q)⟩

/-- Only a literal identity replacing a variable ALREADY declared
    at an open double product can introduce a new edge. -/
theorem reflect (d : D P Γ m T) (r : Ready m) (g : Skew Y (m.sub σ)) :
    (∃ X, Skew X m ∧ Y = X.sub σ) ∨
    ∃ i L, Lookup Γ i L ∧ Double L ∧ σ i = ident Y := by
  obtain ⟨_,_,_,_,_,_,_,_,_,p,k,_,h,s,j,no⟩ := g
  obtain ⟨_,_,t⟩ := r
  obtain ⟨u,v,w,e,z,rfl,rfl⟩ := peelPath t p (k.consume h).feed.step
  obtain ⟨L,b,a,rfl,rfl,l,y,q⟩ := supplyInv k e
  obtain ⟨_,x⟩ := q (Subject.reduction d w.red)
  cases view x with
  | app f arg _ =>
    cases view f with
    | abs body _ c =>
      have h₀ := h.reflect (fresh σ) body rfl
      obtain ⟨_,_,f₀,_,_,t₀⟩ := atBinder h₀ body
      have v := (piParts c).1.symm.trans (.red f₀.red)
      cases a with
      | var i =>
        cases view arg with
        | varAt l₀ z =>
          exact .inr ⟨_,_,l₀,needed (z.trans v) ⟨_,_,t₀⟩,l⟩
      | lam X n =>
        obtain ⟨rfl,o⟩ := Tm.lam.inj l
        cases (fresh σ).fixed o
        obtain ⟨_,_,h₁,r₁⟩ := needed ((identityType arg).symm.trans v) ⟨_,_,t₀⟩
        cases h₁ with
        | nil =>
          have r₂ := readySub r₁ (single X)
          rw [← inst,inst_ren_succ] at r₂
          refine .inl ⟨X,⟨r₂,_,_,_,_,_,_,_,_,w,y rfl,z,h₀,f₀,t₀,?_⟩,rfl⟩
          intro v
          obtain ⟨_,eq⟩ := Tm.pi.inj (same s (mapHead f₀ σ) rfl rfl)
          rw [eq] at j
          have k' := mapHead v (lift σ)
          rw [sub_ren_succ] at k'
          rw [same j (mapHead t₀ (lift σ)) rfl rfl] at no
          exact no k'
        | cons g _ => cases g
      | _ => cases l

/-- One bound for all instances, with no product or normalization
    hypothesis on the images. Only some literal identities are tested. -/
theorem openSource (d : D P Γ m T) (r : Ready m) (a : Acc Skew m)
    (k : ∀ i L Y, Lookup Γ i L → Double L → σ i = ident Y → Acc Skew Y) :
    Acc Skew (m.sub σ) := by
  induction a generalizing T with
  | intro x _ ih =>
    constructor
    intro Y g
    rcases reflect d r g with ⟨X,h,rfl⟩|⟨_,_,t,p,e⟩
    · obtain ⟨_,_,_,_,s⟩ := Chain.sorted d h.active.need
      exact ih X h s h.1
    exact k _ _ _ t p e

/-- In particular, any image whatsoever is allowed in a sort slot.
    All other variables are left fixed. -/
theorem atSort {s : S} (d : D P (sort s :: Γ) m T) (r : Ready m)
    (g : Acc Skew m) (a : Tm S) : Acc Skew (m.inst a) := by
  apply openSource d r g
  intro i L Y h t e
  cases h with
  | zero =>
    obtain ⟨_,_,k,_⟩ := t
    cases k with | cons j _ => cases j
  | succ => cases e

end FrontierResearch.BlockedCalls
