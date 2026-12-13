import FrontierResearch.InertModel.Quiet
import FrontierResearch.Component

namespace FrontierResearch.InertModel.Example
open Tm Regular Root Spines RuleRoute FamilyRoute SortPaths
inductive Level
  | star | box | a | o
open Level

inductive Ax : Level → Level → Prop
  | lower : Ax star box
  | upper : Ax a o

inductive Ru : Level → Level → Level → Prop
  | arrow : Ru star star star
  | poly : Ru box star star
  | other : Ru box star a
  | redex : Ru o o a
  | mixed : Ru star a a

def P : Spec Level := ⟨Ax,Ru⟩
def H : Tm Level := pi (sort star) (var 0)
def K : Tm Level := pi H (var 2)
def Γ : List (Tm Level) := [K,H,sort a]
def call : Tm Level := app (var 0) (app (var 1) H)
def target : Tm Level := app (lam (sort a) (var 0)) (var 2)

private theorem small {s b} (p : Path P star s b) : s = star ∨ s = box := by
  induction p with
  | nil => exact .inl rfl
  | dom _ g i | cod _ g i =>
    rcases i with rfl | rfl <;> cases g <;> first | exact .inl rfl | exact .inr rfl

private theorem onlyStar {s} (p : Path P s s true) : s = star := by
  have t {u b} (p : Path P s u b) : (u = s ∧ b = false) ∨ u ≠ a ∧ (s = star ∨ s = a) := by
    induction p with
    | nil => exact .inl ⟨rfl,rfl⟩
    | dom _ g i =>
      right
      cases g <;> constructor
      all_goals first | intro h; cases h | skip
      all_goals rcases i with ⟨rfl,_⟩ | ⟨_,j⟩
      all_goals first | exact .inl rfl | exact .inr rfl | exact j
    | cod _ g i =>
      cases g
      case mixed => exact i
      all_goals right; constructor
      all_goals first | intro h; cases h | skip
      all_goals rcases i with ⟨rfl,_⟩ | ⟨_,j⟩
      all_goals first | exact .inl rfl | exact .inr rfl | exact j
  rcases t p with ⟨_,u⟩ | ⟨v,y|y⟩
  · cases u
  · exact y
  · exact (v y).elim

theorem quiet : ∀ ⦃s⦄, Path P s s true → Inert P s := by
  intro s g
  cases onlyStar g
  rintro t ⟨_,p⟩ ⟨_,_,_,x,y⟩
  rcases small p with rfl | rfl <;> cases x <;> cases y

theorem separation : Component.Obstruction P ∧ Active P a ∧ EP P ∧
    R P [] H (sort star) ∧ R P [] H (sort a) := by
  have l : R P [] (sort star) (sort box) := .ax Ax.lower
  have r : RigidList.Together P star star := ⟨Reach.refl _ _,Reach.refl _ _⟩
  exact ⟨⟨star,.dom .nil Ru.arrow,.inr ⟨_,_,_,Ax.lower,Ru.poly,r,r⟩⟩,
    ⟨_,_,_,Ax.upper,Ru.redex⟩, postponement quiet,
    .prod l (.start l) Ru.poly,.prod l (.start l) Ru.other⟩

private theorem data : R P [H,sort a] K (sort a) := by
  have t : R P [] (sort a) (sort o) := .ax Ax.upper
  have g : R P [sort a] H (sort star) := .wk separation.2.2.2.1 t
  have v : R P [H,sort a] H (sort star) := .wk g g
  exact .prod v (.wk (.wk (.start t) g) v) Ru.mixed

/-- The type H can be supplied to h:H and expose H again.
    The other component supports a proper final expansion. -/
theorem strict : R P Γ call (var 2) ∧ R P Γ target (sort a) ∧
    Red target (var 2) ∧ D P Γ call target ∧ Final P Γ call target ∧ ¬ R P Γ call target := by
  have t : R P [] (sort a) (sort o) := .ax Ax.upper
  have g : R P [sort a] H (sort star) := .wk separation.2.2.2.1 t
  have h : R P Γ (var 1) H := .wk (.start g) data
  have u : R P Γ H (sort star) := .wk (.wk g g) data
  have k : R P Γ (var 0) (pi H (var 3)) := .start data
  have f : R P Γ (app (var 1) H) H := .app (B := var 0) h u
  have c : R P Γ call (var 2) := .app (B := var 3) k f
  have x : R P Γ (var 2) (sort a) := .wk (.wk (.start t) g) data
  have l : R P Γ (sort a) (sort o) := (valid c).sorts Ax.upper
  have b : R P Γ target (sort a) :=
    .app (B := sort a) (.abs (.start l) (.prod l (.wk l l) Ru.redex)) x
  have r : Red target (var 2) := .beta
  have ordinary := Has.conv rfl (Subject.sound c) (Subject.sound b) (.symm (.red r))
  refine ⟨c,b,r,ordinary,postponement quiet _ _ _ ordinary,?_⟩
  intro bad
  obtain ⟨_,_,j,_,q⟩ := Pair.appInv bad
  have v : Lookup Γ 0 (pi H (var 3)) := .zero
  obtain ⟨_,_,e,_,w⟩ := (Pair.varInv j v).pi_inv
  cases e
  cases FreshSpine.variableOnly w
  cases FreshSpine.variableOnly (i := 2) q

theorem diagonal : Obstruction Delay.P := by
  have h : Delay.P.rule () () () := trivial
  exact ⟨(),(),.dom .nil h,Reach.refl _ _,(),(),(),trivial,h⟩

end FrontierResearch.InertModel.Example
