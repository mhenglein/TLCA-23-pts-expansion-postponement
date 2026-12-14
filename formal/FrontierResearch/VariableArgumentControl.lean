import FrontierResearch.VariableArgumentPlan

namespace FrontierResearch.VariableArgument.Control
open Tm Regular Probe
open PrefixCalls (Walk Match)
open PrefixCalls.Control (wide slim formation step noJoin)
open CompatibleSubstitutions (Plan Head headRen older)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {m T A b : Tm S} {e : S}
  {K : Nat → Prop} {σ : Nat → Tm S}

-- x:A is the newest declaration. In the body of the inner
-- abstraction x becomes index 1, and d becomes index 0.
def body (e : S) := lam (sort e) (app (var 1) (var 0))
def source (e : S) := app (lam (wide e) (body e)) (var 0)
def tail (e : S) := pi (pi (var 0) (sort e)) (pi (var 1) (pi (sort e) W))

private theorem oldHead (d : Plan P K Γ m T) (q : m = lam A b) :
    Head (CompatibleSubstitutions.up K) b := by
  induction d generalizing A b with
  | abs _ _ h _ _ => cases q; exact h
  | reduce _ _ i => exact i q
  | @wk K _ m _ _ _ _ _ i =>
    cases m <;> cases q
    rw [headRen]
    have z : (fun i => CompatibleSubstitutions.up K (under Nat.succ i)) =
        CompatibleSubstitutions.up (fun i => K (i+1)) := by
      funext i; cases i <;> rfl
    rw [z]
    exact i rfl
  | _ => cases q

theorem noPlan (e : S) (T : Tm S) : ¬ Plan P older Γ (body e) T := by
  intro d
  have bad : older 0 := oldHead (A := sort e) (b := app (var 1) (var 0)) d rfl
  exact bad rfl

theorem checked (r : ContextInput.Rules P e) (σ : Nat → Tm S) :
    Check P one σ [wide e,slim e] (body e) (wide e) .tracked := by
  obtain ⟨p,q⟩ := formation r
  have x : R P [slim e] (wide e) (sort e) := .wk p q
  have y : R P [wide e,slim e] (sort e) (sort e) := (valid x).extend x |>.sorts r.ax
  have f : Check P (more one) (lift σ) [sort e,wide e,slim e] (var 1) (wide e) .tracked :=
    .wk (.start x) y
  have h : Check P one σ [wide e,slim e] (wide e) (sort e) .same :=
    .wk (.wk (samePlan p (fun k => nomatch k) _) q) x
  exact .change (.app (B := tail e) f (.forget (.start y)) ⟨0,rfl⟩) h.forget

theorem missed (e : S) : ¬ Match P [slim e] (wide e) (var 0) := by
  rintro ⟨_,_,c,w,h⟩
  cases BareResult.Bare.var.fixed c
  exact noJoin e ⟨_,w,Pair.varInv h .zero⟩

theorem applied (r : ContextInput.Rules P e) :
    R P [slim e] (source e) (wide e) ∧
    Gets P [slim e] .tracked (body e) (wide e) ∧
    Gets P [slim e,slim e] .tracked (body e) (wide e) := by
  obtain ⟨p,q⟩ := formation r
  have x : R P [slim e] (wide e) (sort e) := .wk p q
  have z : R P [slim e] (var 0) (slim e) := .start q
  have f : R P [slim e] (lam (wide e) (body e)) (pi (wide e) (wide e)) :=
    .abs (checked r var).original (.prod x (.wk x x) (r.rule _))
  exact ⟨.app (B := wide e) (.reduce rfl f (.pi (step e) .refl)) z,
    plug (checked r (single (var 0))) z (strict e).1,
    move (checked r var) (.wk q q) (strict e).1⟩

/-- After changing the declaration the only possible assignment of
    the eta-expanded variable is the smaller product. -/
theorem forced (h : R P (slim e :: Γ) (body e) T) : T = slim e := by
  obtain ⟨_,_,l,g,_⟩ := Repair.generation h
  obtain ⟨_,_,f,_,q⟩ := Pair.appInv g
  have z : Red (slim e) _ := Pair.varInv f (.succ .zero)
  unfold slim PrefixCalls.Control.close at z
  obtain ⟨_,_,eq,_,u⟩ := z.pi_inv
  cases eq
  have t := (u.sub (single (var 0))).trans q
  have d : Red (slim e) T := (Red.pi .refl t).trans l
  have n : BareResult.Bare (slim e) :=
    .prod .sort (.prod (.prod .var .sort) (.prod .var (.prod .sort (.app .var .var))))
  exact n.fixed d

theorem result (r : ContextInput.Rules P e) :
    R P [slim e] (body e) (slim e) ∧
    ¬ ∃ U, Walk 0 (wide e) U ∧ R P [slim e] (body e) U := by
  obtain ⟨_,_,d⟩ := (applied r).2.1
  rw [forced d] at d
  refine ⟨d,?_⟩
  rintro ⟨_,w,h⟩
  rw [forced h] at w
  exact noJoin e ⟨_,w,.refl⟩

theorem normal (c : Red (body e) T) : T = body e := by
  obtain ⟨_,_,rfl,d,b⟩ := Root.fromLam c
  cases d.fromSort
  cases (BareResult.Bare.app .var .var).fixed b
  rfl

theorem blocked (e : S) : PrefixCalls.Rigid 0 (source e) := by
  intro U p
  cases p with
  | app f a =>
    cases f with
    | lam x y =>
      cases PrefixCalls.Control.locked e x
      cases normal (e := e) y.red
      cases BareResult.Bare.var.fixed (DelayedTree.AtLevel.reduction a)
      rfl
  | atApp r t =>
    rw [sub_id] at r
    obtain ⟨_,_,h,g,l⟩ := Root.fromApp r
    obtain ⟨_,_,rfl,_,b⟩ := Root.fromLam h
    cases normal b
    cases BareResult.Bare.var.fixed g
    rcases l with rfl | ⟨_,_,eq,v⟩
    · cases t
    · cases eq
      cases normal (e := e) v
      cases t
  | call u =>
    cases u with
    | lam _ w =>
      cases w with
      | app f _ =>
        cases f with
        | keep k => cases k
        | atVar r t => cases BareResult.Bare.var.fixed r; cases t
      | atApp r t => cases (BareResult.Bare.app .var .var).fixed r; cases t
  | useArg d h _ _ =>
    cases PrefixCalls.Control.locked e d
    exact False.elim (PrefixCalls.Control.unstable e h)

theorem bothExclusions (e : S) :
    ¬ Match P [slim e] (wide e) (var 0) ∧
    (∀ U : Tm S, Red (body e) U → ¬ Walk 0 (source e) U) := by
  refine ⟨missed e,?_⟩
  intro U r w
  cases normal r
  cases PrefixCalls.Rigid.walk (blocked e) w

end FrontierResearch.VariableArgument.Control
