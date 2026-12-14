import FrontierResearch.DomainDescentEdge

namespace FrontierResearch.DomainDescent
open Tm Regular
open ResidualCall (Source Site)
universe u
variable {S : Type u} {s t : S} {A B F : Tm S} {u v a b d f g h m n r x : Tm S}
  {σ : Nat → Tm S} {ρ : Nat → Nat} {i j k : Nat} {H : Source S} {F₀ : Tm S → Prop}

/-- A local condition at every lambda, including lambdas in annotations.
    It imposes no condition on product domains by themselves. -/
inductive Cover (F : Tm S → Prop) : Tm S → Prop
  | var {i : _} : Cover F (var i)
  | sort {s : _} : Cover F (sort s)
  | app {f a : _} : Cover F f → Cover F a → Cover F (app f a)
  | pi {A B : _} : Cover F A → Cover F B → Cover F (pi A B)
  | lam {A b : _} : F A → Cover F A → Cover F b → Cover F (lam A b)

structure Stable (F : Tm S → Prop) : Prop where
  sub : ∀ {A}, F A → ∀ σ, F (A.sub σ)
  red : ∀ {A B}, F A → Red A B → F B

theorem Cover.ren (h : Cover F₀ m) (k : Stable F₀) (ρ : Nat → Nat) : Cover F₀ (m.ren ρ) := by
  induction h generalizing ρ with
  | var => exact .var
  | sort => exact .sort
  | app _ _ i j => exact .app (i _) (j _)
  | pi _ _ i j => exact .pi (i _) (j _)
  | lam f _ _ i j =>
    refine .lam ?_ (i _) (j _)
    rw [ren_as_sub]
    exact k.sub f _

theorem Cover.sub (h : Cover F₀ m) (k : Stable F₀) (d : ∀ i, Cover F₀ (σ i)) :
    Cover F₀ (m.sub σ) := by
  have up : ∀ {σ : Nat → Tm S}, (∀ i, Cover F₀ (σ i)) → ∀ i, Cover F₀ (lift σ i) := by
    intro σ x i
    cases i with
    | zero => exact .var
    | succ i => exact (x i).ren k _
  induction h generalizing σ with
  | var => exact d _
  | sort => exact .sort
  | app _ _ i j => exact .app (i d) (j d)
  | pi _ _ i j => exact .pi (i d) (j (up d))
  | lam f _ _ i j => exact .lam (k.sub f _) (i d) (j (up d))

theorem Cover.red (h : Cover F₀ m) (k : Stable F₀) (d : Red m n) : Cover F₀ n := by
  induction d with
  | refl => exact h
  | trans _ _ i j => exact j (i h)
  | app _ _ i j => cases h with | app u v => exact .app (i u) (j v)
  | pi _ _ i j => cases h with | pi u v => exact .pi (i u) (j v)
  | lam r _ i j => cases h with | lam f u v => exact .lam (k.red f r) (i u) (j v)
  | beta =>
    cases h with
    | app u v =>
      cases u with
      | lam _ _ g =>
        apply g.sub k (σ := single _)
        intro i
        cases i with
        | zero => exact v
        | succ => exact .var

theorem Cover.site (h : Cover F₀ m) (t : Site H m n) : F₀ H.ann := by
  induction t with
  | root => cases h with | app u _ => cases u with | lam f _ _ => exact f
  | fn _ i => cases h with | app f _ => exact i f
  | arg _ i => cases h with | app _ a => exact i a
  | ann _ i => cases h with | lam _ u _ => exact i u
  | body _ i => cases h with | lam _ _ b => exact i b
  | dom _ i => cases h with | pi d _ => exact i d
  | cod _ i => cases h with | pi _ b => exact i b

end FrontierResearch.DomainDescent
