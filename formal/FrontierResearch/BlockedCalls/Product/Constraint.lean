import FrontierResearch.BlockedCalls.Product.Hole

namespace FrontierResearch.BlockedCalls.Product
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
open WrappedCalls.Projection WrappedCalls.Descent
open FrontierResearch.Loop (Term s arr)
open Delay (P)
open WrappedCalls.Checks (base)
variable {m n f g a b L X Y A B T U V Z : Term} {Γ : List Term}
  {σ τ : Nat → Term} {i : Nat}

open LossChain (LocalTypes localOfTyped)

private theorem promote (p : Images σ) : Images (lift σ) := by
  rintro (_|i) ρ r
  · exact ⟨(fun _ h => by cases h),fun _ e => by cases e⟩
  rw [lift,ren_ren]
  exact p _ _ (Back.comp (show Back Nat.succ from ⟨Nat.pred,fun _ => rfl⟩) r)

/-- Each first lambda can be checked independently. Its assignment
    need not involve the closed generator or its type. -/
theorem localTransport (c : Clean m) (h : LocalTypes m) (p : Images σ) :
    Clean (m.sub σ) := by
  induction m generalizing σ with
  | var i =>
    have v := (p i id ⟨id,fun _ => rfl⟩).1
    rw [Spines.renId] at v
    exact v
  | sort => intro _ w; cases w
  | app _ _ u v =>
    intro Y w
    exact Or.elim w (u (fun _ t => c _ (.inl t)) h.1 p Y)
      (v (fun _ t => c _ (.inr t)) h.2 p Y)
  | pi _ _ u v =>
    intro Y w
    exact Or.elim w (u (fun _ t => c _ (.inl t)) h.1 p Y)
      (v (fun _ t => c _ (.inr t)) h.2 (promote p) Y)
  | lam =>
    obtain ⟨_,_,_,d⟩ := h
    exact transportClean d c p

private theorem cleanAt (h : Acc Project (pi A B)) : Clean (pi A B) :=
  fun _ e => h.inv ⟨_,_,.nil,e⟩

private theorem start (h : Clean (pi A B)) : Acc Project (pi A B) := by
  constructor
  rintro x ⟨_,_,p,w⟩
  cases p with
  | nil => exact h x w
  | cons j _ => cases j

theorem before (d : Acc Project ((pi A B).inst waitGen))
    (p : LocalTypes (pi A B)) : Acc Project ((pi A B).inst gen) := by
  have u : Clean (pi A B) := by
    intro X w
    obtain ⟨_,v⟩ := Report.sub w (single waitGen)
    exact reflectProject (cleanAt d _ v)
  exact start (localTransport u p (singleImage (Subject.sound genTyped) genInput))

private theorem shape (h : Target (m.inst gen)) : ∃ A B, m = pi A B := by
  obtain ⟨⟨_,_,e⟩,_⟩ := h
  cases m with
  | var i => cases i <;> cases e
  | pi => exact ⟨_,_,rfl⟩
  | _ => cases e

def Pair (m n : Term) :=
  Target m ∧ Target n ∧ Switch m n ∧ Acc Project m ∧ ¬ Acc Project n

/-- For every way to abstract the changed function, a first lambda
    has no ordinary typing in any context, even with other rules. -/
theorem constraint (h : Pair m n) (a : A.inst waitGen = m) (b : A.inst gen = n) :
    ¬ LocalTypes A ∧ ∀ (Q : Spec Unit) Δ T, ¬ D Q Δ A T := by
  subst m n
  obtain ⟨_,_,e⟩ := shape h.2.1
  subst A
  have z : ¬ LocalTypes (pi _ _) := fun p => h.2.2.2.2 (before h.2.2.2.1 p)
  exact ⟨z,fun _ _ _ d => z (localOfTyped d)⟩

theorem oneVariable :
    Failure Project ↔ ∃ A : Term, Pair (A.inst waitGen) (A.inst gen) ∧ ¬ LocalTypes A := by
  rw [projectBoundary]
  constructor
  · rintro ⟨m,n,h⟩
    obtain ⟨c,rfl,rfl⟩ := h.2.2.1.opened
    exact ⟨c,h,(constraint h rfl rfl).1⟩
  rintro ⟨_,h,_⟩
  exact ⟨_,_,h⟩

end FrontierResearch.BlockedCalls.Product
