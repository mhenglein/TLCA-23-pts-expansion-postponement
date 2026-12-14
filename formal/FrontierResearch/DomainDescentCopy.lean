import FrontierResearch.DomainDescentLine

namespace FrontierResearch.DomainDescent
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules Tel prod closedRen closeProd abs closeAbs)
open NormalReturn (arr)
open ExtraArgument.Fixed (NF)
open ActualIdentity (Cut copy old)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z : List (Tm S)} {e p s t : S} {A B X T V E : Tm S}
  {u v a b d g h m r w x y z : Tm S} {i j k l : Nat}

theorem absOuter (Δ : List (Tm S)) (A b : Tm S) :
    abs (Δ ++ [A]) b = lam A (abs Δ b) := by
  induction Δ generalizing b with
  | nil => rfl
  | cons _ _ i => exact i _

theorem prodOuter (Δ : List (Tm S)) (A B : Tm S) :
    prod (Δ ++ [A]) B = pi A (prod Δ B) := by
  induction Δ generalizing B with
  | nil => rfl
  | cons _ _ i => exact i _

theorem copied (r : Rules P e) (z : Tel P Γ)
    (x : R P Γ m T) (t : R P Γ T (sort e)) (v : NF m)
    (d : Z = Δ ++ Γ) (w : m = abs Δ E) (l : T = prod Δ (sort e)) :
    Line P e Z E Γ T (copy Γ m) m := by
  induction z generalizing Δ m T with
  | nil => exact .done x v
  | @cons Γ A s z a p i =>
    have u := Has.prod p t (r.rule _)
    have j := Has.abs x u
    have y := i (Δ := Δ ++ [A]) j u (.lam a v) (by simpa using d)
      (by rw [absOuter, w]) (by rw [prodOuter, l])
    have k := y.last p x d w l
    have g := closeAbs r z j u
    unfold copy sh at k
    rw [NormalTelescope.feedRen, closedRen g] at k
    exact k

theorem Line.packOne (r : Rules P e) (h : Line P e Z E (A :: Γ) (sort e) m b)
    (x : R P Γ A (sort p)) (a : NF A) :
    Line P e Z E Γ (sort e) (pi A m) (pi A b) := by
  induction h with
  | done y v => exact .done (.prod x y (r.rule _)) (.pi a v)
  | cons y k t _ i =>
    obtain ⟨_, g, u⟩ := t
    exact .cons (.prod x y (r.rule _)) (.right a k) ⟨_, g, .right u⟩ i

theorem packed (r : Rules P e) (z : Tel P Γ) (h : Line P e Z E Γ (sort e) m b) :
    Line P e Z E [] (sort e) (prod Γ m) (prod Γ b) := by
  induction z generalizing m b with
  | nil => exact h
  | cons _ a p i => exact i (h.packOne r p a)

theorem Line.arrow (r : Rules P e) (h : Line P e Z E [] (sort e) m b)
    (x : R P [] A (sort e)) (a : NF A) :
    Line P e Z E [] (sort e) (arr A m) (arr A b) := by
  induction h with
  | done y v => exact .done (SingleChange.arrow r x y) (.pi a (v.ren _))
  | cons y k t _ i =>
    obtain ⟨_, g, u⟩ := t.wk y x
    exact .cons (SingleChange.arrow r x y) (.right a (k.ren _)) ⟨_, g, .right u⟩ i

theorem tracked (r : Rules P e) (z : Tel P Z) (x : R P Z E (sort e)) (v : NF E)
    (d : Red (old Z E) X) (k : Cut X V) : Tracked P e Z E [] X V := by
  have t := copied r z x (z.valid.sorts r.ax) v (Z := Z) (E := E) (Δ := []) rfl rfl rfl
  exact ((packed r z t).arrow r (closeProd r z x) (z.normalProd v)).atStep d k

end FrontierResearch.DomainDescent
