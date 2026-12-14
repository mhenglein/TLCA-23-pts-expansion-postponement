import FrontierResearch.SortArgumentTest
import FrontierResearch.PairWitness.Minimal

namespace FrontierResearch.SortArgument
open Tm Regular Uniqueness
open HeadCall (CanType)
open PairWitness (nodes)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {m T : Tm S}

theorem count (e : S) : nodes (five e) = 5 := rfl

theorem fixed {e : S} (r : Red (five e) T) : T = five e := by
  obtain ⟨_,_,rfl,a,b⟩ := Root.fromLam r
  obtain ⟨_,rfl,c⟩ := ContextForce.spine b
  cases a.fromSort
  cases c.fromSort
  rfl

def nonApp : Tm S → Prop
  | .app _ _ => False
  | _ => True

/-- No lambda anywhere, even in an annotation, has an application
    as its immediate body. Applications elsewhere are unrestricted. -/
def NoAppliedBody : Tm S → Prop
  | .sort _ | .var _ => True
  | .app f a | .pi f a => NoAppliedBody f ∧ NoAppliedBody a
  | .lam A b => NoAppliedBody A ∧ NoAppliedBody b ∧ nonApp b

private theorem pos (m : Tm S) : 0 < nodes m := by
  cases m <;> simp [nodes] <;> omega

theorem small (h : nodes m < 5) : NoAppliedBody m := by
  induction m with
  | var | sort => trivial
  | app x y i j | pi x y i j =>
    have := pos x
    have := pos y
    simp only [nodes] at h
    exact ⟨i (by omega),j (by omega)⟩
  | lam A b i j =>
    have := pos A
    have := pos b
    simp only [nodes] at h
    refine ⟨i (by omega),j (by omega),?_⟩
    cases b with
    | app x y =>
      have := pos x
      have := pos y
      simp only [nodes] at h
      omega
    | _ => trivial

section
open Delay (star)
local notation "O" => Delay.P
variable {Δ : List (Tm Unit)} {t U : Tm Unit}

private theorem declared {i} (v : Valid O .only Δ) (l : Lookup Δ i U) :
    R O Δ U star := by
  induction l with
  | zero =>
    obtain ⟨_,x⟩ := ProductHead.previous (v.vars .zero)
    exact .wk x x
  | succ _ ih =>
    obtain ⟨_,x⟩ := ProductHead.previous (v.vars .zero)
    exact .wk (ih (valid x)) x

private theorem sorted (n : nonApp t) (d : R O Δ t U) :
    ∃ V, R O Δ t V ∧ R O Δ V star := by
  cases view (Subject.sound d) with
  | varAt l _ => exact ⟨_,(valid d).vars l,declared (valid d) l⟩
  | ax _ _ => exact ⟨star,(valid d).sorts trivial,(valid d).sorts trivial⟩
  | prod a b k _ =>
    obtain ⟨_,z⟩ := ProductHead.someSort d (.prod a b k)
    exact ⟨star,z,(valid d).sorts trivial⟩
  | abs =>
    obtain ⟨_,_,_,x,v⟩ := Repair.generation d
    exact ⟨_,.abs x v,v⟩
  | app => cases n

private theorem asInfer (d : D O Δ t U) (c : CanType O Δ t) : Repair.Infer O Δ t U := by
  obtain ⟨_,k⟩ := c
  obtain ⟨_,l,r⟩ := (unique Reflection.oneSort.1 d (Subject.sound k)).join
  exact ⟨_,l,.reduce rfl k r⟩

private theorem inferOne (v : Valid O .only Δ) (d : D O Δ t U)
    (h : NoAppliedBody t) : Repair.Infer O Δ t U := by
  induction t generalizing Δ U with
  | var => apply asInfer d; cases view d with | varAt l _ => exact ⟨_,v.vars l⟩
  | sort => apply asInfer d; cases view d with | ax a _ => exact ⟨_,v.sorts a⟩
  | pi A B i j =>
    apply asInfer d
    cases view d with
    | prod x y r _ =>
      have a := Repair.exactSort (i v x h.1)
      exact ⟨_,.prod a (Repair.exactSort (j (v.extend a) y h.2)) r⟩
  | lam A b i j =>
    apply asInfer d
    cases view d with
    | abs y k _ =>
      obtain ⟨_,x⟩ := domain k
      have a := Repair.exactSort (i v x h.1)
      obtain ⟨_,_,l⟩ := j (v.extend a) y h.2.1
      obtain ⟨_,u,z⟩ := sorted h.2.2 l
      exact ⟨_,.abs u (.prod a z (show Delay.P.rule () () () from trivial))⟩
  | app f a i j =>
    apply asInfer d
    cases view d with
    | app x y _ =>
      obtain ⟨_,u,g⟩ := i v x h.1
      obtain ⟨_,_,rfl,p,_⟩ := u.pi_inv
      obtain ⟨_,t,b⟩ := j v y h.2
      obtain ⟨_,l,r⟩ := ((Conv.red p).symm.trans (.red t)).join
      exact ⟨_,.app (.reduce rfl g (.pi l .refl)) (.reduce rfl b r)⟩
end

private theorem erased (h : NoAppliedBody m) : NoAppliedBody (Collapse.erase m) := by
  induction m with
  | var | sort => trivial
  | pi _ _ i j | app _ _ i j => exact ⟨i h.1,j h.2⟩
  | lam A b i j =>
    refine ⟨i h.1,j h.2.1,?_⟩
    have n := h.2.2
    cases b <;> exact n

/-- Arbitrarily large subjects with this restriction work in all
    systems satisfying the reforming condition, including functional
    systems and systems having a rule for every pair of inputs. -/
theorem infer (c : Reforms P) (v : Valid P .only Γ) (d : D P Γ m T)
    (h : NoAppliedBody m) : Repair.Infer P Γ m T := by
  have g : Valid Delay.P .only (Γ.map Collapse.erase) := by
    cases Γ with
    | nil => exact valid (show R Delay.P [] Delay.star Delay.star from .ax trivial)
    | cons => exact valid (Collapse.typing (v.vars .zero))
  obtain ⟨_,_,x⟩ := inferOne g (Collapse.typing d) (erased h)
  obtain ⟨_,k,q,_⟩ := Reflection.reflection c d x
  obtain ⟨_,l,r⟩ := q.symm.join
  exact ⟨_,l,.reduce rfl k r⟩

theorem finalStep (c : Reforms P) (v : Valid P .only Γ) (d : D P Γ m T)
    (h : NoAppliedBody m) (t : NoAppliedBody T) : Final P Γ m T := by
  obtain ⟨_,l,k⟩ := infer c v d h
  rcases regular d with ⟨_,rfl⟩ | ⟨_,q⟩
  · cases l.fromSort
    exact .inl k
  · exact .inr ⟨_,_,k,Repair.exactSort (infer c v q t),l⟩

theorem smaller (c : Reforms P) (v : Valid P .only Γ) (d : D P Γ m T)
    (h : nodes m < 5) : CanType P Γ m := by
  obtain ⟨_,_,k⟩ := infer c v d (small h)
  exact ⟨_,k⟩

/-- Ordinary validity suffices when the declarations also obey
    the syntactic hypothesis. No condition on intermediate proofs. -/
theorem context (c : Reforms P) (d : D P Γ m T) (g : ∀ A ∈ Γ, NoAppliedBody A) :
    Valid P .only Γ := by
  induction d with
  | ax => exact ⟨fun a => .ax a, fun h => by cases h⟩
  | start d i | wk _ d _ i =>
    have v := i (fun A a => g A (List.mem_cons_of_mem _ a))
    exact v.extend (Repair.exactSort (infer c v d (g _ (List.mem_cons_self ..))))
  | prod _ _ _ i _ | app _ _ i _ | conv _ _ _ _ i _ | reduce _ _ _ i => exact i g
  | abs _ _ _ i => exact i g

theorem restrictedEP (c : Reforms P) (d : D P Γ m T)
    (g : ∀ A ∈ Γ, NoAppliedBody A) (h : NoAppliedBody m) (t : NoAppliedBody T) :
    Final P Γ m T := finalStep c (context c d g) d h t

end FrontierResearch.SortArgument
