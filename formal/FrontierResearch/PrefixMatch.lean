import FrontierResearch.PrefixCalls

namespace FrontierResearch.PrefixCalls
open Tm Regular DelayedTree
universe u v
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {A b a c T U X Y : Tm S} {e : S}

/-- The original argument need not have the written type. Only the
    endpoint on the argument side has a typing requirement. -/
def Match (P : Spec S) (Γ : List (Tm S)) (A a : Tm S) :=
  ∃ c Y, Red a c ∧ Walk 0 A Y ∧ R P Γ c Y

theorem direct (d : R P Γ (app (lam A b) a) T) (p : Walk 0 A Y) (h : R P Γ a Y) :
    ∃ U, Walk 0 T U ∧ R P Γ (b.inst a) U := by
  obtain ⟨_,_,f,_,l⟩ := Pair.appInv d
  obtain ⟨_,_,q,g,_⟩ := Repair.generation f
  obtain ⟨_,_,eq,_,k⟩ := q.pi_inv
  cases eq
  obtain ⟨_,u,v⟩ := p.substitute .refl g h
  obtain ⟨_,z,t⟩ := u.project ((k.sub (single a)).trans l)
  exact ⟨_,z,.reduce rfl v t⟩

theorem matched (d : R P Γ (app (lam A b) a) T) (r : Red a c)
    (p : Walk 0 A Y) (h : R P Γ c Y) :
    ∃ U, Red T U ∧ R P Γ (b.inst c) U := by
  obtain ⟨_,_,f,_,l⟩ := Pair.appInv d
  obtain ⟨B,_,q,g,_⟩ := Repair.generation f
  obtain ⟨_,_,eq,_,k⟩ := q.pi_inv
  cases eq
  obtain ⟨_,u,v⟩ := p.substitute .refl g h
  have t := (k.sub (single a)).trans l
  obtain ⟨_,z,w⟩ := Conv.join ((Conv.red t).symm.trans (.red ((Root.arg B r).trans u.red)))
  exact ⟨_,z,.reduce rfl v w⟩

theorem stationary (d : R P Γ (app (lam A b) a) T)
    (p : Walk 0 A Y) (s : ∀ {U}, Red Y U → U = Y) : Match P Γ A a := by
  obtain ⟨_,_,f,h,_⟩ := Pair.appInv d
  obtain ⟨_,_,q,_,_⟩ := Repair.generation f
  obtain ⟨_,_,eq,l,_⟩ := q.pi_inv
  cases eq
  obtain ⟨_,z,w⟩ := Conv.join ((Conv.red l).symm.trans (.red p.red))
  cases s w
  exact ⟨_,_,.refl,p,.reduce rfl h z⟩

open HeadCall (Recover CanType)

/-- This reduction works separately in each P, even without a distinguished sort. -/
def Calls (P : Spec S) :=
  ∀ {Γ A b a T}, R P Γ (app (lam A b) a) T → ¬ Match P Γ A a →
    (∀ V, Red (b.inst a) V → ¬ Walk 0 (app (lam A b) a) V) → Recover P Γ (b.inst a)

theorem calls : HeadCall.Test P ↔ Calls P := by
  refine ⟨fun t _ _ _ _ _ d _ _ => t d,?_⟩
  intro h Γ A b a T d
  apply Classical.byContradiction
  intro fail
  apply fail
  apply h d
  · rintro ⟨c,_,r,p,g⟩
    obtain ⟨_,_,j⟩ := matched d r p g
    exact fail ⟨_,Root.arg b r,_,j⟩
  · intro V l p
    obtain ⟨_,_,j⟩ := p.preserve d
    exact fail ⟨_,l,_,j⟩

open Universal (Ω)
open PairWitness (hide box)
open SortArgument (five)

theorem product (r : ContextInput.Rules P e) (out : ∀ {s t}, P.rule s t e → t = e)
    (w : R P Γ (hide e A b a) (sort e)) (m : Match P Γ A a) :
    CanType P (hide e A b a :: Γ) (five e) := by
  obtain ⟨c,_,l,p,h⟩ := m
  obtain ⟨_,z,y⟩ := matched (b := box e b) w l p h
  rw [z.fromSort,PairWitness.openBox] at y
  have f := (PairWitness.root e A b a).red
  exact SortArgument.fromProduct r out w f (f.trans (PairWitness.boxRed e (Root.arg b l))) y

def Remaining (P : Spec S) (e : S) :=
  ∀ {Γ A b a I}, R P Γ (hide e A b a) (sort e) →
    R P Γ I (sort e) → Erasing.One I (b.inst a) →
    ¬ Match P Γ A a →
    (∀ X Y, ¬ Walk 0 (hide e A b a) (pi X Y)) →
    (∀ V, Red (b.inst a) V → ¬ Walk 0 I V) →
    CanType P (hide e A b a :: Γ) (five e)

theorem restrict (e : S) (r : ContextInput.Rules P e) (out : ∀ {s t}, P.rule s t e → t = e) :
    SortArgument.Small P e ↔ Remaining P e := by
  constructor
  · exact fun h _ _ _ _ _ w i k _ _ _ => h w i k
  intro h Γ A b a I w i k
  apply Classical.byContradiction
  intro fail
  have f := (PairWitness.root e A b a).red
  apply fail
  apply h w i k
  · exact fun m => fail (product r out w m)
  · intro X Y c
    exact fail (SortArgument.fromProduct r out w f c.red (c.sorting w))
  · intro V l c
    have m := SortArgument.applyAtSort r w f
    unfold PairWitness.up at m
    rw [inst_ren_succ] at m
    have y := Has.reduce rfl m (l.ren Nat.succ)
    have s := (valid y).sorts r.ax
    exact fail ⟨_,.abs (.wk y s) (.prod s (.wk (.wk (c.sorting i) w) s) (r.rule _))⟩

theorem universal : (∀ (I : Type v) (H : Spec I), EP H) ↔ Remaining Ω none :=
  SortArgument.smallCriterion.trans
    (restrict _ ContextForce.rules (fun j => (DisjointProduct.ruleFresh j).mpr rfl))

theorem diagonal : EP Delay.P ↔ Remaining Delay.P () :=
  SortArgument.singleSmall.trans (restrict _ ⟨trivial,fun _ => trivial⟩ (fun _ => rfl))

end FrontierResearch.PrefixCalls
