import WorldWitness
import FrontierResearch.PredicateHeadSplit

namespace FrontierResearch.IdentityHead
open Tm Regular Root Uniqueness
open Spines (Spine feed renId changeH)
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules anywhere)
open ClosedReturn (identity H)
open ClosedWorld (K World Lower Upper)
open TwinStream (Head)
open WeakHead (Step)
universe u
variable {S : Type u} {P : Spec S} {e s : S}
  {Γ Δ : List (Tm S)} {ρ : Nat → Nat} {σ : Nat → Tm S} {j : Nat}
  {X Y A B T U f d k i m n b a : Tm S} {xs : List (Tm S)}

def generic (i : Tm S) := app (app (i.ren Nat.succ |>.ren Nat.succ) (var 1)) (var 0)

def supply (X a : Tm S) : Nat → Tm S
  | 0 => a
  | 1 => X
  | j+2 => var j

theorem plug (i X a : Tm S) :
    (generic i).sub (supply X a) = app (app i X) a := by
  unfold generic
  rw [sub, sub, sub, sub_ren, sub_ren]
  change app (app (i.sub var) X) a = _
  rw [sub_id]

theorem genericType (r : Rules P e) (d : D P Γ i (H e)) :
    D P (var 0 :: sort e :: Γ) (generic i) (var 1) := by
  have z := (valid d).sorts r.ax
  have x : D P (sort e :: Γ) (var 0) (sort e) := .start z
  have g : D P (var 0 :: sort e :: Γ) (i.ren Nat.succ |>.ren Nat.succ) (H e) :=
    .wk (.wk d z) x
  have y : D P (var 0 :: sort e :: Γ) (var 1) (sort e) := .wk x x
  have h : D P (var 0 :: sort e :: Γ) (app (i.ren Nat.succ |>.ren Nat.succ) (var 1))
      (pi (var 1) (var 2)) := .app (B := pi (var 0) (var 1)) g y
  exact .app (B := var 2) h (.start x)

theorem varNotSort (c : Conv (var j) (sort s)) : False := by
  obtain ⟨_, p, q⟩ := c.join
  cases NF.var.frozen p
  cases q.fromSort

theorem varNotPi (c : Conv (var j) (pi A B)) : False := by
  obtain ⟨_, p, q⟩ := c.join
  obtain ⟨_, _, rfl, _⟩ := q.pi_inv
  cases NF.var.frozen p

theorem noHead (d : D P Γ m (var j)) :
    (∀ A B, m ≠ pi A B) ∧ (∀ A b, m ≠ lam A b) ∧ (∀ s, m ≠ sort s) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro A B rfl
    cases view d with
    | prod _ _ _ c => exact varNotSort c.symm
  · rintro A b rfl
    cases view d with
    | abs _ _ c => exact varNotPi c.symm
  · rintro s rfl
    cases view d with
    | ax _ c => exact varNotSort c.symm

theorem prefixType (d : D P Γ (feed f xs) T) : ∃ U, D P Γ f U := by
  induction xs generalizing f with
  | nil => exact ⟨_, d⟩
  | cons _ _ ih =>
    obtain ⟨_, k⟩ := ih d
    cases view k with
    | app y _ _ => exact ⟨_, y⟩

theorem onlySecond (d : D P (var 0 :: sort e :: Γ) (feed (var j) xs) (var 1))
    (h : j < 2) : j = 0 ∧ xs = [] := by
  cases xs with
  | nil =>
    change D _ _ (var j) _ at d
    cases view d with
    | varAt l c =>
      cases l with
      | zero => exact ⟨rfl, rfl⟩
      | succ l =>
        cases l with
        | zero => exact (varNotSort (s := e) c.symm).elim
        | succ => omega
  | cons a xs =>
    obtain ⟨_, u⟩ := prefixType (f := app (var j) a) (xs := xs) d
    cases view u with
    | app v _ _ =>
      cases view v with
      | varAt l c =>
        cases l with
        | zero => exact (varNotPi (j := 1) c).elim
        | succ l =>
          cases l with
          | zero => exact (ClosedWorld.disjoint (e := e) c).elim
          | succ => omega

/-- A weak-head reduction with fresh variables is enough to obtain
    actual projection for every pair of raw arguments. -/
def Returns (i : Tm S) := Head (generic i) (var 0)

theorem Returns.apply (r : Returns i) (X a : Tm S) :
    Head (app (app i X) a) a := by
  have p := HeadFrame.mapHead r (supply X a)
  rw [plug] at p
  exact p

theorem returnsOfDemand (r : Rules P e) (d : D P Γ i (H e))
    (h : PredicateHead.Demands (supply X a) (generic i)) : Returns i := by
  obtain ⟨j, xs, f, p⟩ := h
  have k : j < 2 := by
    cases j with
    | zero => decide
    | succ j =>
      cases j with
      | zero => decide
      | succ j => exact (f j rfl).elim
  obtain ⟨rfl, rfl⟩ := onlySecond (Subject.reduction (genericType r d) p.red) k
  exact p

theorem ofProduct (r : Rules P e) (d : D P Γ i (H e))
    (h : Red (app (app i X) a) (pi A B)) : Returns i := by
  rw [← plug] at h
  obtain ⟨_, _, y⟩ := HeadFrame.readyOf (WeakHead.standard h)
  rcases PredicateHead.splitPi y with ⟨_, _, p⟩ | q
  · exact ((noHead (Subject.reduction (genericType r d) p.red)).1 _ _ rfl).elim
  · exact returnsOfDemand r d q

end FrontierResearch.IdentityHead
