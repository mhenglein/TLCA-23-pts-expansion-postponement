import FrontierResearch.PolyReturnFinal

namespace FrontierResearch.FixedPredicate
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalReturn (arr)
open ActualIdentity (ident)
universe u
variable {S : Type u} {e : S} {A T F b a z : Tm S} {σ : Nat → Tm S}

/-- Quantify over a type, a predicate on it, and an element. -/
def predTy (e : S) (A : Tm S) := arr A (sort e)
def plain (A F : Tm S) := pi A (app (sh F) (var 0))
def delayed (A F : Tm S) := pi A (app (sh F) (app (ident (sh A)) (var 0)))
def bind (e : S) (T : Tm S) := pi (sort e) (pi (predTy e (var 0)) T)

def simple (e : S) := bind e (plain (var 1) (var 0))
def simpleOld (e : S) := bind e (delayed (var 1) (var 0))

def new (e : S) := bind e (arr (plain (var 1) (var 0)) (plain (var 1) (var 0)))
def old (e : S) := bind e (arr (plain (var 1) (var 0)) (delayed (var 1) (var 0)))
def actual (e : S) := lam (sort e) (lam (predTy e (var 0)) (ident (plain (var 1) (var 0))))

theorem plainSub (A F : Tm S) (σ : Nat → Tm S) :
    (plain A F).sub σ = plain (A.sub σ) (F.sub σ) := by
  simp only [plain, sub, sh, sub_ren_succ]; rfl

theorem delayedSub (A F : Tm S) (σ : Nat → Tm S) :
    (delayed A F).sub σ = delayed (A.sub σ) (F.sub σ) := by
  simp only [delayed, sub, ident, sh, sub_ren_succ]; rfl

theorem plainInst (F z : Tm S) : (app (sh F) (var 0)).inst z = app F z := by
  change app ((sh F).inst z) z = _
  rw [inst_ren_succ]

theorem delayedInst (A F z : Tm S) :
    (app (sh F) (app (ident (sh A)) (var 0))).inst z = app F (app (ident A) z) := by
  change app ((sh F).inst z) (app (ident ((sh A).inst z)) z) = _
  rw [inst_ren_succ, inst_ren_succ]

theorem simpleOne (e : S) : Erasing.One (simpleOld e) (simple e) :=
  .cod (.cod (.cod (.arg (.beta (b := var 0)))))

theorem one (e : S) : Erasing.One (old e) (new e) :=
  .cod (.cod (.cod (.cod (.arg (.beta (b := var 0))))))

theorem normal (e : S) : NF (new e) ∧ NF (actual e) ∧ NF (simple e) := by
  have h : NF (plain (var 1) (var 0) : Tm S) :=
    .pi .var (.app .var .var (by intro _ _ u; cases u))
  exact ⟨.pi .sort (.pi (.pi .var .sort) (.pi h (h.ren _))),
    .lam .sort (.lam (.pi .var .sort) (.lam h .var)), .pi .sort (.pi (.pi .var .sort) h)⟩

end FrontierResearch.FixedPredicate
