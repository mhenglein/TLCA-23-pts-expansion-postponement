import FrontierResearch.SortedBody
import FrontierResearch.ArgumentCriterionRun

namespace FrontierResearch.SortedBody
open Tm Regular ContextStep
open HeadCall (Recover CanType)
open NormalIdentity (checker seven)
open SortArgument (call five)
open PairWitness (nodes hide root)
open ArgumentCriterion (Run)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e : S}
  {A t a I J U W : Tm S}

/-- Under x, k has index one. Under d, x has index one. -/
def body (e : S) := app (var 1) (lam (sort e) (var 1))
def arg (e : S) := sh (call e)

theorem counts (e : S) :
    nodes (body e) = 5 ∧ nodes (arg e) = 3 ∧ (body e).inst (arg e) = seven e :=
  ⟨rfl,rfl,rfl⟩

theorem stable (e : S) :
    (∀ {v}, Red (body e) v → v = body e) ∧
    (∀ {v}, Red (arg e) v → v = arg e) ∧
    (∀ {v}, Red ((body e).inst (arg e)) v → v = seven e) := by
  refine ⟨?_,fun h => BareResult.Bare.fixed (.app .var .sort) h,fun h => NormalIdentity.fixed h⟩
  intro v h
  obtain ⟨_,rfl,l⟩ := ContextForce.spine h
  obtain ⟨_,_,rfl,p,q⟩ := Root.fromLam l
  cases p.fromSort
  cases BareResult.Bare.var.fixed q
  rfl

/-- Having the required sort on some common reduct is enough.
    The declared type of k need not change. -/
theorem use (r : ContextInput.Rules P e) (i : R P Γ I (sort e))
    (y : R P Γ (call e) J) (l : Red I U) (p : Red J U) (z : R P Γ U (sort e)) :
    R P (checker e I :: Γ) (seven e) (sort e) := by
  have s := (valid i).sorts r.ax
  have f := Has.prod s (.wk i s) (r.rule _)
  have k := Has.prod f (.wk s f) (r.rule _)
  have v := Has.abs (.wk (.reduce rfl y p) s) (.prod s (.wk z s) (r.rule _))
  exact .app (B := sort e) (.reduce rfl (.start k) (.pi ((Red.pi .refl (l.ren Nat.succ)).ren Nat.succ) .refl))
    (.wk v k)

/-- The premises of sorted substitution in the prefix extended by k. -/
theorem prepare (ax : P.ax e e) (rule : P.rule e e e) (i : R P Γ I (sort e)) :
    R P Γ (checker e I) (sort e) ∧
    R P (sh I :: checker e I :: Γ) (body e) (sort e) ∧
    R P Γ (lam (NormalIdentity.family e I) (sort e)) (checker e I) := by
  have s := (valid i).sorts ax
  have f := Has.prod s (.wk i s) rule
  have k := Has.prod f (.wk s f) rule
  have x := Has.wk i k
  have u := (valid (Has.start x)).sorts ax
  have m := Has.abs (.wk (.start x) u) (.prod u (.wk (.wk x x) u) rule)
  have fn := Has.wk (.start k) x
  simp only [ren,ren_ren] at fn m
  exact ⟨k,.app (B := sort e) fn m,.abs (.wk s f) k⟩

/-- A single root step in the type of x. The head variable in J
    need not be named in the test. Every reduct of J stays an application. -/
def Mismatch (I J : Tm S) :=
  (∃ A t a, I = app (lam A t) a ∧ J = t.inst a) ∧
  (∀ U, Red J U → ∃ f b, U = app f b ∧ ∀ D m, f ≠ lam D m)

theorem Mismatch.step (h : Mismatch I J) : Erasing.One I J := by
  obtain ⟨⟨_,_,_,rfl,rfl⟩,_⟩ := h
  exact .beta

theorem Mismatch.shift (h : Mismatch I J) : Mismatch (sh I) (sh J) := by
  obtain ⟨⟨A,t,a,rfl,rfl⟩,p⟩ := h
  refine ⟨⟨sh A,underOne t,sh a,rfl,ren_inst _ _ _⟩,?_⟩
  intro U l
  have q := l.ren Nat.pred
  rw [Thin.lower] at q
  obtain ⟨_,_,eq,k⟩ := p _ q
  cases U with
  | app f b =>
    refine ⟨f,b,rfl,?_⟩
    cases eq
    rintro _ _ rfl
    exact k _ _ rfl
  | _ => cases eq

theorem Mismatch.strict (h : Mismatch I J) : ¬ Red J I := by
  obtain ⟨⟨_,_,_,rfl,rfl⟩,p⟩ := h
  intro l
  obtain ⟨_,_,eq,k⟩ := p _ l
  cases eq
  exact k _ _ rfl

end FrontierResearch.SortedBody
