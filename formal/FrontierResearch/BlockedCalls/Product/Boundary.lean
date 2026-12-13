import FrontierResearch.BlockedCalls.Product.Switch

namespace FrontierResearch.BlockedCalls.Product
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
open WrappedCalls.Projection WrappedCalls.Descent
open FrontierResearch.Loop (Term s arr)
open Delay (P)
open WrappedCalls.Checks (base)
variable {m n f g a b L X Y A B T U V Z : Term} {Γ : List Term}
  {σ τ : Nat → Term} {i : Nat}


def Target (m : Term) :=
  (∃ A B, m = pi A B) ∧ D P [] m s ∧ Red m base

def Failure (r : Term → Term → Prop) := ∃ m, Target m ∧ ¬ Acc r m

def Boundary (r : Term → Term → Prop) :=
  ∃ m n, Target m ∧ Target n ∧ Switch m n ∧ Acc r m ∧ ¬ Acc r n

private theorem previous (e : Changes m n) (v : ∃ A B, n = pi A B) :
    ∃ A B, m = pi A B := by
  induction e with
  | done => exact v
  | more h _ ih =>
    obtain ⟨_,_,rfl⟩ := ih v
    cases h <;> exact ⟨_,_,rfl⟩

private theorem cross {r : Term → Term → Prop} (a : D P [] m s) (t : Target n)
    (e : Changes m n) (k : Acc r m) (v : ¬ Acc r n) : Boundary r := by
  induction e with
  | done => exact (v k).elim
  | @more x y z h q ih =>
    have d := Subject.reduction a h.red
    by_cases j : Acc r y
    · exact ih d t j v
    have l : Target y := ⟨previous q t.1,d,q.red.trans t.2.2⟩
    exact ⟨x,y,⟨previous (.more h q) t.1,a,h.red.trans l.2.2⟩,l,h,k,j⟩

private theorem single {r : Term → Term → Prop}
    (basic : ∀ {m}, SilentArgs m → D P [] m s → Acc r m)
    (copy : ∀ {m n}, Copy m n → Acc r n → Acc r m) :
    Failure r ↔ Boundary r := by
  constructor
  · rintro ⟨_,⟨⟨_,_,rfl⟩,d,v⟩,b⟩
    obtain ⟨n,p,t,g⟩ := prepare d
    have y : Target n := by
      refine ⟨?_,t,g.red.trans v⟩
      cases g
      exact ⟨_,_,rfl⟩
    obtain ⟨_,c,j,e⟩ := delayAll p t
    exact cross j y e (basic c j) (fun w => b (copy g w))
  rintro ⟨_,_,_,q,_,_,v⟩
  exact ⟨_,q,v⟩

theorem projectBoundary : Failure Project ↔ Boundary Project :=
  single SilentArgs.project Copy.project

theorem fullBoundary : Failure (Move false) ↔ Boundary (Move false) :=
  single SilentArgs.full Copy.full

theorem withLoss :
    (∃ Γ, LossChain.Run P Γ (Loss P Γ)) ↔ Boundary Project := by
  rw [← projectBoundary,LossChain.simpleTarget]
  constructor
  · rintro ⟨_,_,d,v,b⟩; exact ⟨_,⟨⟨_,_,rfl⟩,d,v⟩,b⟩
  rintro ⟨_,⟨⟨_,_,rfl⟩,d,v⟩,b⟩
  exact ⟨_,_,d,v,b⟩

end FrontierResearch.BlockedCalls.Product

