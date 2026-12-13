import FrontierResearch.TypedDiamondTest

/-! A diamond with disjoint steps. The first contracts in the domain
    of a product. The second contracts the body at its root. -/
namespace FrontierResearch.DisjointProduct
open Tm Regular ContextStep
open Erasing (Term One bind e)
open Universal (Ω Code)
open TypedDiamond (Three Diamond Meet)
open HeadCall (Recover)

def call (G C : Term) := app (sh (lam G C)) (var 0)

def top (G C : Term) := pi G (call G C)
def first (G J C : Term) := pi J (call G C)
def second (G C : Term) := pi G C
def bottom (J C : Term) := pi J C

variable {Γ : List Term} {A b G J C W Z : Term}

theorem beta (G C : Term) : One (call G C) C := by
  have h := One.beta (A := sh G) (b := underOne C) (a := var 0)
  rwa [cancel] at h

theorem square (p : One G J) (C : Term) :
    Diamond (top G C) (first G J C) (second G C) (bottom J C) := by
  refine ⟨.dom p,.cod (beta G C),.cod (beta G C),.dom p,?_⟩
  intro Z l r
  obtain ⟨_,_,rfl,x,_⟩ := l.pi_inv
  obtain ⟨_,_,eq,_,y⟩ := r.pi_inv
  cases eq
  exact .pi x y

private theorem abstractBody (g : R Ω Γ G e) (t : R Ω (G :: Γ) C e) :
    R Ω Γ (lam G C) (pi G e) :=
  .abs t (.prod g ((valid t).sorts ContextForce.rules.ax) (ContextForce.rules.rule _))

/-- The application on the fresh variable needs no conversion at
    all in the source. Only the changed declaration reduces its domain. -/
theorem atVariable (g : R Ω Γ G e) (t : R Ω (G :: Γ) C e)
    (j : R Ω Γ J e) (r : Red G J) : R Ω (J :: Γ) (call G C) e := by
  exact .app (B := e) (.reduce rfl (.wk (abstractBody g t) j) (.pi (r.ren Nat.succ) .refl)) (.start j)

theorem three (g : R Ω Γ G e) (j : R Ω Γ J e) (p : One G J)
    (t : R Ω (G :: Γ) C e) :
    Three [] (bind Γ (top G C)) (bind Γ (first G J C)) (bind Γ (second G C)) :=
  ⟨Erasing.close (T := pi G (call G C)) (.prod g (atVariable g t g .refl) trivial),
   Erasing.close (T := pi J (call G C)) (.prod j (atVariable g t j p.red) trivial),
   Erasing.close (T := pi G C) (.prod g t trivial)⟩

/-- The argument is a variable with exactly the written domain.
    The function too has a product with that *same* domain. -/
def Exact (Γ : List Term) (A b : Term) :=
  R Ω (A :: Γ) (var 0) (sh A) ∧
    ∃ B, R Ω (A :: Γ) (sh (lam A b)) (pi (sh A) B)

theorem exactDomain (w : R Ω Γ (before A b) e) : Exact Γ A b := by
  obtain ⟨_,_,x,t,_⟩ := Pair.form w
  obtain ⟨_,_,_,f,_⟩ := Pair.appInv t
  obtain ⟨_,_,l,_,_⟩ := Pair.appInv f
  obtain ⟨_,_,_,u,v⟩ := Repair.generation l
  exact ⟨.start x,_,.abs u v⟩

theorem exactBody (g : R Ω Γ G e) (t : R Ω (G :: Γ) C e) : Exact Γ G C := by
  exact ⟨.start g,e,.wk (abstractBody g t) g⟩

end FrontierResearch.DisjointProduct
