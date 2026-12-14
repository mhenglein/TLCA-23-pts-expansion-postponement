import FrontierResearch.ArgumentCriterionRun

namespace FrontierResearch.ArgumentCriterion
open Tm Regular PrefixCalls DelayedTree BareResult Probe VariableArgument
open ExtraArgument.Fixed (NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e : S}
  {a b A B C D E F T U : Tm S}

/-- A path to a stationary term, even if its outer constructor is a lambda. -/
def Stops (a : Tm S) := ∃ b, Walk 0 a b ∧ Stable (some 0) b

theorem unshift (h : Stops (a.ren Nat.succ)) : Stops a := by
  obtain ⟨b,w,t⟩ := h
  have g : Admits (some 0) (some 0) (fun i => var (S := S) (Nat.pred i)) :=
    fun i _ => ⟨_,Nat.zero_le _,rfl⟩
  refine ⟨_,?_,t.ren g⟩
  have p := w.sub (l := 0) (σ := fun i => var (Nat.pred i)) g
  rw [← ren_as_sub,← ren_as_sub,ren_ren] at p
  simpa only [Nat.pred_succ,ren_as_sub,sub_id] using p

/-- Until the root is contracted, only the annotation can move.
    The argument survives in V, so it cannot be skipped. -/
private theorem first (p : Round 0 (call A) U) :
    Stops A ∨ ∃ B, Round 0 A B ∧ U = call B := by
  cases p with
  | app f a =>
    cases f with
    | lam x y =>
      cases (Bare.app .var .var).fixed y.red
      cases Bare.var.fixed (AtLevel.reduction a)
      exact .inr ⟨_,x,rfl⟩
  | atApp r t =>
    rw [sub_id] at r
    obtain ⟨_,_,h,g,l⟩ := Root.fromApp r
    obtain ⟨_,_,rfl,_,b⟩ := Root.fromLam h
    cases (Bare.app .var .var).fixed b
    cases Bare.var.fixed g
    rcases l with rfl | ⟨_,_,eq,v⟩
    · cases t
    · cases eq
      cases neutral v
      cases t
  | call b =>
    cases b with
    | app _ z =>
      cases z with
      | keep k => cases k
      | atVar r t => cases Bare.var.fixed r; cases t
    | atApp r t => cases neutral r; cases t
  | useArg d h _ _ => exact .inl ⟨_,.single d,h⟩

theorem detect (c : Walk 0 (call A) V) : Stops A := by
  generalize eq : call A = m at c
  generalize z : (V : Tm S) = n at c
  induction c generalizing A with
  | nil => cases eq; cases z
  | cons p _ i =>
    cases eq
    rcases first p with h | ⟨_,r,e⟩
    · exact h
    obtain ⟨_,w,t⟩ := i e.symm z
    exact ⟨_,.cons r w,t⟩

theorem probeIff : Walk 0 (call A) V ↔ Stops A := by
  refine ⟨detect,?_⟩
  rintro ⟨_,w,h⟩
  exact Walk.atRoot w (fun r => h.normal r) (app (var 3) (var 0)) (var 1)

/-- The product domains on the two sides may differ and reduce independently. -/
theorem strip (c : Run ((pi A (pi B (pi C W))).inst a) T)
    (d : Red ((pi D (pi E (pi F V))).inst a) T) : Stops a := by
  have w := c.triple d
  change Walk 0 (call (((a.ren Nat.succ).ren Nat.succ).ren Nat.succ)) V at w
  exact unshift (unshift (unshift (detect w)))

theorem Transfer.stops (t : Transfer a) : Stops a := by
  let test := fun m => pi (var 0) (pi (var 0) (pi (var 0) (S := S) m))
  have c : Change (test W) (test V) := .under (.under (.under (.walk (probe (by decide)))))
  obtain ⟨_,p,q⟩ := t c
  exact strip (.one p) q

theorem transferIff (h : ∀ {b}, Red a b → NonLam b) : Transfer a ↔ Ready a := by
  refine ⟨fun t => ?_,Ready.transfer⟩
  obtain ⟨_,w,s⟩ := t.stops
  exact ⟨_,w,(fun r => s.normal r),h w.red⟩

end FrontierResearch.ArgumentCriterion
