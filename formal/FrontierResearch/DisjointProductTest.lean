import FrontierResearch.DisjointProduct

namespace FrontierResearch.DisjointProduct
open Tm Regular ContextStep ContextInput
open Erasing (Term One bind e)
open Universal (Ω Code)
open TypedDiamond (Three Diamond Meet)
open HeadCall (Recover)
universe u

variable {Γ : List Term} {A b G J C m U a : Term} {p : Code}

/-- A fresh variable keeps the occurrence of m as a visible argument.
    Its declaration may change arbitrarily on the return path. -/
def watch (U m : Term) := pi (pi U e) (app (var 0) (sh m))

theorem watchType (v : R Ω Γ m U) (u : R Ω Γ U (sort p)) : R Ω Γ (watch U m) e := by
  have s := ((valid u).extend u).sorts ContextForce.rules.ax
  have k : R Ω Γ (pi U e) e := .prod u s trivial
  exact .prod k (.app (B := e) (.start k) (.wk v k)) trivial

theorem watchDrop (g : Valid Ω .only Γ) (d : Recover Ω Γ (watch U m)) : Recover Ω Γ m := by
  obtain ⟨_,r,_,h⟩ := d
  obtain ⟨_,_,rfl,_,s⟩ := r.pi_inv
  obtain ⟨_,rfl,l⟩ := ContextForce.spine s
  obtain ⟨_,z⟩ := codomain h
  obtain ⟨_,_,_,x,_⟩ := Pair.appInv z
  exact ContextForce.drop g ⟨_,l,_,x⟩

def Match (Γ : List Term) (G J C : Term) :=
  Meet (bind Γ (first G J C)) (bind Γ (second G C))

/-- Only the product body needs a typing after the declaration change.
    We never assume its previous type has survived. -/
theorem recover (j : R Ω Γ J e) (l : One G J) (d : Match Γ G J C) :
    Recover Ω (J :: Γ) C :=
  TypedDiamond.reopen ((valid j).extend j)
    ((TypedDiamond.meet (TypedDiamond.close (square l C) Γ)).mp d)

/-- Under g the assignment of λd:e.g a does not mention g.
    In particular the body C uses its parameter exactly once. -/
def saved (A b a : Term) :=
  pi e (sh (sh (app (app (var 0) a) (app (lam A b) a))))

def body (A b a : Term) := watch (saved A b a) (subject none a)

/-- The two variable calls must admit their exact written domains
    in the source. All three upper corners are closed and sorted at e. -/
def Test := ∀ {Γ A b a},
  let G := before A b
  let J := after A b
  let C := body A b a
  Exact Γ A b → Exact Γ G C →
  Three [] (bind Γ (top G C)) (bind Γ (first G J C)) (bind Γ (second G C)) →
  Match Γ G J C

theorem necessary (t : TypedDiamond.Test) : Test := by
  intro Γ A b a G J C _ _ h
  exact t h (TypedDiamond.close (square (one A b) C) Γ)

/-- Use the product assigned before changing the domain. Its body is
    h a ((λx:A.b) a), whose formation does not require typing b[a/x]. -/
theorem build {B L : Term} (k : R Ω Γ (var 0) (checker none A B))
    (f : R Ω Γ (lam A b) (pi A B)) (g : R Ω Γ (before A b) e)
    (y : R Ω Γ a L) (l : Red A L) :
    R Ω (before A b :: Γ) (body A b a) e := by
  have d := input ContextForce.rules k f g y l
  have t := (useBefore k f g y l).2
  have s : R Ω (before A b :: Γ) e e := (valid d).sorts ContextForce.rules.ax
  exact watchType d (.prod s (.wk (.wk t g) s) (ContextForce.rules.rule _))

theorem sufficient (t : Test) : HeadCall.Test Ω := by
  intro Γ A b a T d
  obtain ⟨_,_,m,y,_⟩ := Pair.appInv d
  obtain ⟨B,_,r,x,w⟩ := Repair.generation m
  obtain ⟨_,_,eq,l,_⟩ := r.pi_inv
  cases eq
  obtain ⟨g,j,_⟩ := ContextForce.encode ContextForce.rules x w y l
  have v := prepare ContextForce.rules w
  have k : R Ω (checker none A B :: Γ) (var 0) (checker none (sh A) (underOne B)) :=
    .start v
  have h := build k (.wk (.abs x w) v) g (.wk y v) (l.ren Nat.succ)
  have p := one (sh A) (underOne b)
  have z := t (a := sh a) (exactDomain g) (exactBody g h) (three g j p h)
  have u := recover j p z
  exact ContextForce.decode ContextForce.rules w
    (watchDrop ((valid j).extend j) u)

theorem criterion : (∀ (I : Type u) (P : Spec I), EP P) ↔ Test :=
  ⟨fun ep => necessary (TypedDiamond.criterion.mp ep),
    fun t => HeadCall.universal.mpr (sufficient t)⟩

end FrontierResearch.DisjointProduct
