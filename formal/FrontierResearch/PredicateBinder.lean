import FrontierResearch.FixedPredicateFinal

namespace FrontierResearch.PredicateBinder
open Tm Regular
open ExtraArgument.Fixed (NF)
open ContextStep (sh)
open NormalReturn (arr)
open ClosedReturn (identity)
open ActualIdentity (ident)
universe u
variable {S : Type u} {e t : S} {A X F g b a n : Tm S} {r h : Tm S}

/-- Two fixed operators. The first keeps an identity in argument position. -/
def predTy (X : Tm S) (e : S) := arr X (sort e)
def base (e : S) :=
  pi (sort e) (arr (predTy (var 0) e) (predTy (var 0) e))

def applyTo (r A F a : Tm S) := app (app (app r A) F) a

def delay (X a : Tm S) := app (ident X) a

def before (e : S) :=
  lam (sort e) (lam (predTy (var 0) e)
    (lam (var 1) (app (var 1) (delay (var 2) (var 0)))))

def after (e : S) :=
  lam (sort e) (lam (predTy (var 0) e) (lam (var 1) (app (var 1) (var 0))))

def testTy (e : S) := predTy (base e) e
def declares (e : S) (g : Tm S) := pi (testTy e) (app (var 0) (sh g))
def old (e : S) := declares e (before e)
def new (e : S) := declares e (after e)

theorem step (e : S) : Erasing.One (before e) (after e) :=
  .body (.body (.body (.arg (.beta (b := var 0)))))

theorem one (e : S) : Erasing.One (old e) (new e) :=
  .cod (.arg (step e))

theorem normal (e : S) : NF (base e) ∧ NF (after e) ∧ NF (testTy e) ∧ NF (new e) := by
  have b : NF (base e) := .pi .sort (.pi (.pi .var .sort) (.pi .var .sort))
  have n : NF (after e) := .lam .sort (.lam (.pi .var .sort)
    (.lam .var (.app .var .var (by intro _ _ h; cases h))))
  have t : NF (testTy e) := .pi b .sort
  exact ⟨b, n, t, .pi t (.app .var (n.ren _) (by intro _ _ h; cases h))⟩

theorem tree (e : S) : PolyReturn.Tree e 0 (base e) :=
  .all (.arrow (.arrow (.param (by decide)) .base) (.arrow (.param (by decide)) .base))

end FrontierResearch.PredicateBinder
