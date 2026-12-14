import FrontierResearch.DelayedTreeChain
import FrontierResearch.ChangeTest

namespace FrontierResearch.DelayedTree.Control
open Tm TypeChange Regular BareResult
open Delay (P star)

-- The prefix is v:★, u:v, h:★ → ★. Both w and z have type C.
def C := pi star star
def Γ := [C,var 0,star]
def target := pi C (app (var 1) (app (var 0) star))
def simple := pi C (app (lam C (app (var 2) (app (var 0) star))) (var 0))

-- The inner binder y has the open domain v → ★. Only after filling y
-- does the subterm y u reduce to ★. The outer binder w survives applied.
def openTy : Tm Unit := pi (var 4) star
def arg : Tm Unit := lam (var 4) star
def inner : Tm Unit := app (var 3) (app (var 1) (app (var 0) (var 4)))
def outer := app (lam openTy inner) arg
def source := pi C (app (lam C outer) (var 0))

theorem simpleCover : Cover simple target := by
  refine .pi (Cover.refl _) (.useArg (T := C) (.pi .sort .sort)
    (.tree (.node .leaf .leaf)) (.keep trivial) ?_)
  exact .app (.keep trivial) (.app (.keep trivial) .sort)

theorem nested : Cover source target := by
  refine .pi (Cover.refl _) (.useArg (T := C) (.pi .sort .sort)
    (.tree (.node .leaf .leaf)) (.keep trivial) (.call ?_))
  exact .app (.keep trivial) (.app (.keep trivial) (.atApp (.beta (b := star)) .leaf))

theorem bareTarget : Bare target := .prod (.prod .sort .sort) (.app .var (.app .var .sort))

private theorem arrow {Δ : List (Tm Unit)} (v : Valid P .only Δ) : R P Δ C star := by
  have s : R P Δ star star := v.sorts trivial
  exact .prod s (.wk s s) trivial

theorem formation : R P Γ source star := by
  have s : R P [] star star := .ax trivial
  have v := Has.start s
  have h := arrow ((valid v).extend v)
  have c : R P Γ C star := arrow ((valid h).extend h)
  have z := arrow ((valid c).extend c)
  let Δ := C :: C :: Γ
  have validΔ : Valid P .only Δ := (valid z).extend z
  have r : R P Δ (var 4) star := validΔ.vars (.succ (.succ (.succ (.succ .zero))))
  have t : R P Δ star star := validΔ.sorts trivial
  have y : R P Δ openTy star := .prod r (.wk t r) trivial
  have f : R P Δ arg openTy := .abs (.wk t r) y
  have u : R P (openTy :: Δ) (var 4) (var 5) :=
    (validΔ.extend y).vars (.succ (.succ (.succ (.succ .zero))))
  have g : R P (openTy :: Δ) (app (var 0) (var 4)) star :=
    .app (B := star) (.start y) u
  have w : R P (openTy :: Δ) (var 1) C := .wk (.start z) y
  have k : R P (openTy :: Δ) (var 3) C := (validΔ.extend y).vars (.succ (.succ (.succ .zero)))
  have m : R P (openTy :: Δ) inner star := .app (B := star) k (.app (B := star) w g)
  have o : R P Δ outer star :=
    .app (B := star) (.abs m (.prod (u := ()) y (.wk t y) trivial)) f
  exact .prod c (.app (B := star) (.abs o (.prod (u := ()) z t trivial)) (.start c)) trivial

theorem application {b B a X : Tm Unit} (d : R P (source :: Γ) b B)
    (g : R P Γ a X) (k : Conv source X) : ∃ U, Cover (B.inst a) U ∧ R P Γ (b.inst a) U :=
  bare nested bareTarget k d g

theorem moved {b B : Tm Unit} (d : R P (source :: Γ) b B) :
    ∃ U, Cover B U ∧ R P (target :: Γ) b U :=
  move nested .refl d (sorting nested formation)

theorem inhabited :
    R P Γ target star ∧ ∃ U, Cover (source.ren Nat.succ) U ∧
      R P (target :: Γ) (var 0) U ∧ ¬ R P (target :: Γ) (var 0) (source.ren Nat.succ) := by
  have d := sorting nested formation
  obtain ⟨_,p,g⟩ := moved (.start formation)
  refine ⟨d,_,p,g,fun t => ?_⟩
  have bad := (bareTarget.rename Nat.succ).fixed (Pair.varInv t .zero)
  cases bad

theorem strict : ¬ Change source target := by
  intro p
  cases p with
  | pi _ q =>
    cases q with
    | app x _ => cases x
    | hit _ t => cases t

theorem hidden : Cover ChangeTest.H ChangeTest.X ∧
    ¬ ∃ Y, Change ChangeTest.H Y ∧ Red ChangeTest.X Y :=
  ⟨.call (.pi .sort (.keep trivial)),ChangeTest.hidden.2.2.2.1⟩

-- C011 uses a sort variable v, a function f:v → ★ and a variable z:v.
-- The bound parameter of (λx:v.f x) z cannot be discarded.
open Probe
universe u
variable {S : Type u}

private theorem still {U : Tm S} (p : Cover W U) : U = W := by
  cases p with
  | app f a =>
    have r := Cover.reduction f
    obtain ⟨_,_,rfl,g,k⟩ := Root.fromLam r
    cases Bare.var.fixed g
    cases (Bare.app .var .var).fixed k
    cases Bare.var.fixed (Cover.reduction a)
    rfl
  | atApp r t =>
    rw [sub_id] at r
    obtain ⟨_,_,h,g,l⟩ := Root.fromApp r
    obtain ⟨_,_,rfl,d,b⟩ := Root.fromLam h
    cases Bare.var.fixed d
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
  | useArg d h _ _ =>
    cases Bare.var.fixed (Cover.reduction d)
    have q := h.closed (fun _ => var 0)
    cases q

private theorem stuck {U : Tm S} (p : Chain W U) : U = W := by
  generalize e : W = m at p
  induction p with
  | one d => cases e; exact still d
  | trans _ _ i j => exact (j (e.trans (i e).symm)).trans (i e)

theorem limited (S : Type u) : ¬ Cofinal (paths S) := by
  intro h
  have c : Chain (W : Tm S) V := (exactTest _).mp h
  cases stuck c

theorem typedLimit :
    R P Probe.Control.Γ₄ Probe.Control.call W ∧ R P Probe.Control.Γ₄ (var 0) V ∧
    ¬ ∃ U, Chain W U ∧ R P Probe.Control.Γ₄ (var 0) U :=
  ⟨Probe.Control.input.1,Probe.Control.premises.2.2,
    fun h => limited Unit ((Probe.Control.typedTest _).mp h)⟩

-- Both negative conditions in Remaining can hold even for a success.
open PairWitness (hide box)
def input (e : S) : Tm S := hide e (var 3) (app (var 3) (var 0)) (var 1)
def prefixOf (e : S) : List (Tm S) := [sort e, var 1, pi (var 0) (sort e), sort e]

private theorem unmoved {e : S} {U : Tm S} (p : Cover (input e) U) : U = input e := by
  cases p with
  | app f a =>
    have r := Cover.reduction f
    obtain ⟨_,_,rfl,g,k⟩ := Root.fromLam r
    cases Bare.var.fixed g
    cases (Bare.prod .sort (.app .var .var)).fixed k
    cases Bare.var.fixed (Cover.reduction a)
    rfl
  | atApp r t =>
    rw [sub_id] at r
    obtain ⟨_,_,h,g,l⟩ := Root.fromApp r
    obtain ⟨_,_,rfl,d,b⟩ := Root.fromLam h
    cases Bare.var.fixed d
    cases (Bare.prod .sort (.app .var .var)).fixed b
    cases Bare.var.fixed g
    rcases l with rfl | ⟨_,_,eq,v⟩
    · cases t
    · cases eq
      cases (Bare.prod .sort (.app .var .var)).fixed v
      cases t with | node _ z => cases z
  | call b =>
    cases b with
    | pi _ u =>
      cases u with
      | app _ z =>
        cases z with
        | keep k => cases k
        | atVar r t => cases Bare.var.fixed r; cases t
      | atApp r t => cases (Bare.app .var .var).fixed r; cases t
  | useArg d h _ _ =>
    cases Bare.var.fixed (Cover.reduction d)
    cases h.closed (fun _ => var 0)

private theorem frozen {e : S} {U : Tm S} (p : Chain (input e) U) : U = input e := by
  generalize h : input e = m at p
  induction p with
  | one d => cases h; exact unmoved d
  | trans _ _ i j => exact (j (h.trans (i h).symm)).trans (i h)

def Example (Q : Spec S) (e : S) :=
    R Q (prefixOf e) (input e) (sort e) ∧ R Q (prefixOf e) W (sort e) ∧
    Erasing.One (W : Tm S) V ∧
    (∀ X Y, ¬ Chain (input e) (pi X Y)) ∧
    (∀ Z : Tm S, Red V Z → ¬ Chain W Z) ∧
    HeadCall.CanType Q (input e :: prefixOf e) (SortArgument.five e)

theorem exampleFor {Q : Spec S} {e : S} (r : ContextInput.Rules Q e) : Example Q e := by
  have s : R Q [] (sort e) (sort e) := .ax r.ax
  have k : R Q [sort e] (pi (var 0) (sort e)) (sort e) :=
    .prod (.start s) (.wk (.wk s s) (.start s)) (r.rule _)
  have x := Has.wk (.start s) k
  have y := (valid (Has.start x)).sorts r.ax
  have z : R Q (prefixOf e) (var 1) (var 3) := .wk (.start x) y
  have d : R Q (prefixOf e) (var 3) (sort e) := .wk (.wk x x) y
  have f : R Q (prefixOf e) (var 2) (pi (var 3) (sort e)) := .wk (.wk (.start k) x) y
  have j : R Q (prefixOf e) V (sort e) := .app (B := sort e) f z
  have b : R Q (var 3 :: prefixOf e) (app (var 3) (var 0)) (sort e) :=
    .app (B := sort e) (.wk f d) (.start d)
  have u := (valid z).sorts r.ax
  have p := Has.prod d (.wk u d) (r.rule _)
  have q := Has.prod (.wk u d) (.wk b (.wk u d)) (r.rule _)
  have w : R Q (prefixOf e) (input e) (sort e) := .app (B := sort e) (.abs q p) z
  have i : R Q (prefixOf e) W (sort e) := .app (B := sort e) (.abs b p) z
  refine ⟨w,i,.beta (b := app (var 3) (var 0)),?_,?_,?_⟩
  · intro X Y c; cases frozen c
  · intro Z g c; cases neutral g; cases stuck c
  · have m := SortArgument.applyAtSort r w (PairWitness.root _ _ _ _).red
    have a := (valid m).sorts r.ax
    exact ⟨_,.abs (.wk m a) (.prod a (.wk (.wk j w) a) (r.rule _))⟩

theorem bothSystems : Example Universal.Ω none ∧ Example P () :=
  ⟨exampleFor ContextForce.rules,exampleFor ⟨trivial,fun _ => trivial⟩⟩

end FrontierResearch.DelayedTree.Control
