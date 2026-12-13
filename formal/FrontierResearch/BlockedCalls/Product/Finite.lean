import FrontierResearch.BlockedCalls.Product.Observe

namespace FrontierResearch.BlockedCalls.Product
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
open WrappedCalls.Projection WrappedCalls.Descent
open FrontierResearch.Loop (Term s arr)
open Delay (P)
open WrappedCalls.Checks (base)
variable {m n f g a b L X Y A T U V Z : Term} {Γ : List Term}
  {σ τ : Nat → Term} {i : Nat}

namespace Example

def Ends (w : Term) := Acc Project w ∧ Acc (Move false) w

private def All : Term → Prop
  | var _ | sort _ => True
  | app f a | pi f a => All f ∧ All a
  | lam A b => Ends A ∧ All A ∧ All b

private theorem raw (p : All m) : Clean m ∧ Visible m := by
  have wrap : ∀ {m i Y}, Wrap i m Y → All m → Ends Y := by
    intro m i Y w
    induction w with
    | here => exact fun h => h.1.1.1
    | left _ ih | dom _ ih => exact fun h => ih h.1
    | right _ ih | cod _ ih => exact fun h => ih h.2
    | ann _ ih => exact fun h => ih h.2.1
    | body _ ih => exact fun h => ih h.2.2
  induction m with
  | var | sort => exact ⟨(fun _ h => by cases h),fun _ h => by cases h⟩
  | app _ _ l r | pi _ _ l r =>
    exact ⟨fun X w => Or.elim w ((l p.1).1 X) ((r p.2).1 X),
      fun X w => Or.elim w ((l p.1).2 X) ((r p.2).2 X)⟩
  | lam _ _ l r =>
    constructor
    · intro X h
      rcases h with h|h|h
      · cases h with
        | direct => exact p.1.1
        | wrap w => exact (wrap w p.2.2).1
      · exact (l p.2.1).1 _ h
      exact (r p.2.2).1 _ h
    intro X h
    rcases h with ⟨rfl,_⟩|h|h
    · exact p.1.2
    · exact (l p.2.1).2 _ h
    exact (r p.2.2).2 _ h

private theorem endsAt {C : Term} (h : Head m (pi A C)) (p : All (pi A C)) : Ends m := by
  constructor <;> constructor <;> rintro X ⟨_,_,j,t⟩ <;> rw [same j h rfl rfl] at t
  · exact (raw p).1 X t
  exact (raw p).2 X t

private def simple : Term → Bool
  | app _ _ => false
  | _ => true

private def flat : Term → Bool
  | var _ | sort _ => true
  | app f a | pi f a => flat f && flat a
  | lam L b => simple L && flat L && flat b

private theorem check (t : flat m = true) : All m := by
  induction m with
  | var | sort => trivial
  | app _ _ u v | pi _ _ u v =>
    obtain ⟨l,r⟩ := (Bool.and_eq_true _ _).mp t
    exact ⟨u l,v r⟩
  | lam L b u v =>
    obtain ⟨z,y⟩ := (Bool.and_eq_true _ _).mp t
    obtain ⟨r,x⟩ := (Bool.and_eq_true _ _).mp z
    refine ⟨?_,u x,v y⟩
    cases L with
    | app => cases r
    | pi => exact endsAt .nil (u x)
    | _ =>
      constructor <;> constructor <;> rintro _ ⟨_,_,h,_⟩ <;>
        cases h with | cons k _ => cases k

private theorem outer (e : Ends (test X g)) (p : All (test X g)) : Ends (container X g) :=
  endsAt .nil ⟨⟨check (m := lam (arr B s) s) rfl,e,p,trivial,trivial⟩,trivial⟩

theorem finite :
    Ends (container E waitGen) ∧ Ends (container E gen) ∧ Ends (container B gen) :=
  ⟨outer (endsAt otherHead (check rfl)) (check rfl),
    outer (endsAt realHead (check rfl)) (check rfl),
    outer (endsAt sameHead (check rfl)) (check rfl)⟩

theorem leaves :
    (∀ x, ¬ Project x E) ∧ (∀ x, ¬ Project x B) ∧ (∀ x, ¬ Move false x B) := by
  refine ⟨?_,?_,(WrappedCalls.Loop.stops false 0).2.2⟩
  · rintro _ ⟨_,_,h,t⟩
    cases h with
    | cons j _ => cases j
    | nil =>
      simp only [s,ident,Report,or_false,false_or] at t
      cases t with | direct z => cases z | wrap z => cases z
  rintro _ ⟨_,_,j,q⟩
  cases j with | cons t _ => cases t | nil => simp [Report,s] at q

end Example

end FrontierResearch.BlockedCalls.Product
