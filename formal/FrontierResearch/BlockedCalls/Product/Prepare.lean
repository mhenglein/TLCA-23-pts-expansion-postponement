import FrontierResearch.BlockedCalls.Product.Choices

namespace FrontierResearch.BlockedCalls.Product
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
open WrappedCalls.Projection WrappedCalls.Descent
open FrontierResearch.Loop (Term s arr)
open Delay (P)
open WrappedCalls.Checks (base)
variable {m n f g a b L X Y A B T U V Z : Term} {Γ : List Term}
  {σ τ : Nat → Term} {i : Nat}


/-- Outside an exact copy of gen, every application has a
    nonidentity argument. These are concrete terms, not constants. -/
inductive Prepared : Term → Prop
  | source : Prepared gen
  | var {i : Nat} : Prepared (var i)
  | sort : Prepared s
  | app {f a : Term} : Prepared f → Prepared a → Plain a → Prepared (app f a)
  | lam {A b : Term} : Prepared A → Prepared b → Prepared (lam A b)
  | pi {A b : Term} : Prepared A → Prepared b → Prepared (pi A b)

theorem Prepared.ren (p : Prepared m) (ρ : Nat → Nat) : Prepared (m.ren ρ) := by
  induction p generalizing ρ with
  | source =>
    rw [ren_as_sub,TypeEquation.closed genTyped _]
    exact .source
  | var => exact .var
  | sort => exact .sort
  | lam _ _ u v => exact .lam (u _) (v _)
  | pi _ _ u v => exact .pi (u _) (v _)
  | @app f a _ _ w u v =>
    refine .app (u _) (v _) ?_
    intro Y h
    cases a with
    | lam A b =>
      have q := (Tm.lam.inj h).2
      have z : b = Tm.var 0 := by
        cases b with
        | var j => cases j <;> cases q; rfl
        | _ => cases q
      subst b
      exact w _ rfl
    | _ => cases h

theorem Prepared.masked (p : Prepared m) : Prepared (mask m) :=
  .app (.lam .sort (p.ren _)) .sort (by intro Y e; cases e)

theorem atSort (d : D P Γ m s) : Plain m := by
  rintro Y rfl
  cases view d with
  | abs _ _ c =>
    obtain ⟨_,p,q⟩ := c.join
    obtain ⟨_,_,e,_⟩ := p.pi_inv
    cases q.fromSort.symm.trans e

theorem Copy.plain (t : Copy m n) (p : Plain m) : Plain n := by
  intro Y h
  cases t with
  | lam u v =>
    have e := (Tm.lam.inj h).2
    cases e
    cases v
    exact p _ rfl
  | _ => cases h

/-- For an auxiliary family or erased type no operational
    simulation is needed. Delay every argument. -/
theorem prepareType (d : D P Γ m T) : ∃ n, Prepared n ∧ D P Γ n T ∧ Red n m := by
  induction m generalizing Γ T with
  | var => exact ⟨_,.var,d,.refl⟩
  | sort => exact ⟨_,.sort,d,.refl⟩
  | app f a u v =>
    cases view d with
    | app t h e =>
      obtain ⟨_,p,g,w⟩ := u t
      obtain ⟨_,q,j,r⟩ := v h
      have k := (unmask _).red.trans r
      exact ⟨_,.app p q.masked (by intro X c; cases c),
        .conv rfl (.app g (maskTyped j)) (sortOf d) ((Conv.red (Root.arg _ k)).trans e),
        .app w k⟩
  | pi f a u v =>
    cases view d with
    | prod t h _ e =>
      obtain ⟨_,p,g,w⟩ := u t
      obtain ⟨_,q,j,r⟩ := v h
      exact ⟨_,.pi p q,.conv rfl (.prod g (underNew j g w) trivial) (sortOf d) e,.pi w r⟩
  | lam f a u v =>
    cases view d with
    | abs t l e =>
      obtain ⟨_,k⟩ := domain l
      obtain ⟨_,p,g,w⟩ := u k
      obtain ⟨_,q,j,r⟩ := v t
      exact ⟨_,.lam p q,.conv rfl (abstractAt g (underNew j g w)) (sortOf d)
        ((Conv.red (.pi w .refl)).trans e),.lam w r⟩

end FrontierResearch.BlockedCalls.Product

