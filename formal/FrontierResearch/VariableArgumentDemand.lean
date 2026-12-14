import FrontierResearch.VariableArgument

namespace FrontierResearch.VariableArgument
open Tm Regular Repair
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {A B T U X Y m a f b : Tm S} {s : S} {σ : Nat → Tm S}

/-- Three conclusions for an assigned type. No mode changes the subject. -/
inductive Demand where
  | loose
  | tracked
  | same

def Rel : Demand → Tm S → Tm S → Prop
  | .loose => Red
  | .tracked => Change
  | .same => Eq

variable {r : Demand} {E : Nat → Demand}

theorem Rel.refl (r : Demand) (T : Tm S) : Rel r T T := by
  cases r
  · exact Red.refl
  · exact Change.refl _
  · exact Eq.refl _

theorem Rel.red (h : Rel r T U) : Red T U := by
  cases r
  · exact h
  · exact Change.red h
  · rw [show T = U from h]; exact .refl

theorem Rel.ren (h : Rel r T U) (ρ : Nat → Nat) : Rel r (T.ren ρ) (U.ren ρ) := by
  cases r
  · exact Red.ren h ρ
  · exact Change.ren h ρ
  · rw [show T = U from h]; exact Eq.refl _

theorem Rel.project (h : Rel r T U) (d : Red T X) : ∃ V, Rel r X V ∧ Red U V := by
  cases r
  · exact Conv.join ((Conv.red d).symm.trans (.red h))
  · exact Change.project h d
  · rw [← show T = U from h]
    exact ⟨_,Eq.refl _,d⟩

def Gets (P : Spec S) (Γ : List (Tm S)) (r : Demand) (m T : Tm S) :=
  ∃ U, Rel r T U ∧ R P Γ m U

theorem Gets.infer (g : Gets P Γ r m T) : Infer P Γ m T := by
  obtain ⟨_,h,d⟩ := g
  exact ⟨_,h.red,d⟩

theorem Gets.same (g : R P Γ m T) (r : Demand) : Gets P Γ r m T :=
  ⟨_,.refl _ _,g⟩

theorem Gets.precise (g : Gets P Γ .same m T) : R P Γ m T := by
  obtain ⟨_,p,d⟩ := g
  rw [show T = _ from p]
  exact d

/-- Only the intermediate demand needs the argument to be a variable.
    Check it after applying the map, so a replaced variable need not qualify. -/
def Allows : Demand → Tm S → Prop
  | .tracked, a => ∃ i, a = var i
  | _, _ => True

theorem Gets.apply (g : Gets P Γ r f (pi A B)) (d : Infer P Γ a A)
    (h : Allows r a) : Gets P Γ r (app f a) (B.inst a) := by
  obtain ⟨_,t,y⟩ := d
  cases r with
  | same => exact .same (.app (.reduce rfl g.precise (.pi t .refl)) y) _
  | loose =>
    obtain ⟨_,l,z⟩ := g.infer
    obtain ⟨_,_,rfl,u,v⟩ := l.pi_inv
    obtain ⟨_,x,w⟩ := Conv.join ((Conv.red u).symm.trans (.red t))
    exact ⟨_,v.sub (single a),.app (.reduce rfl z (.pi x .refl)) (.reduce rfl y w)⟩
  | tracked =>
    obtain ⟨i,rfl⟩ := h
    obtain ⟨_,l,z⟩ := g
    obtain ⟨_,_,rfl,u,v⟩ := Change.product l
    obtain ⟨_,x,w⟩ := Conv.join ((Conv.red u).symm.trans (.red t))
    exact ⟨_,v.plug i,.app (.reduce rfl z (.pi x .refl)) (.reduce rfl y w)⟩

theorem Gets.abstract (g : Gets P (A :: Γ) .tracked b B)
    (p : R P Γ (pi A B) (sort s)) : Gets P Γ .tracked (lam A b) (pi A B) := by
  obtain ⟨_,c,d⟩ := g
  have k := Change.under (A := A) c
  exact ⟨_,k,.abs d (k.sorting p)⟩

def more (E : Nat → Demand) : Nat → Demand
  | 0 => .same
  | i+1 => E i

structure Images (P : Spec S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S)
    (E : Nat → Demand) : Prop where
  ok : Valid P .only Δ
  get : ∀ {i A}, Lookup Γ i A → Gets P Δ (E i) (σ i) (A.sub σ)

theorem Images.tail (v : Images P (A :: Γ) Δ σ E) :
    Images P Γ Δ (fun i => σ (i+1)) (fun i => E (i+1)) where
  ok := v.ok
  get h := by
    have g := v.get (.succ h)
    rwa [sub_ren _ Nat.succ] at g

theorem Images.extend (v : Images P Γ Δ σ E) (a : R P Δ (A.sub σ) (sort s)) :
    Images P (A :: Γ) (A.sub σ :: Δ) (lift σ) (more E) where
  ok := v.ok.extend a
  get h := by
    cases h with
    | zero =>
      rw [sub_ren_succ]
      exact .same (.start a) _
    | succ l =>
      obtain ⟨_,p,g⟩ := v.get l
      rw [sub_ren_succ]
      exact ⟨_,p.ren _,.wk g a⟩

end FrontierResearch.VariableArgument
