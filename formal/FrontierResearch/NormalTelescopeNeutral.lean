import FrontierResearch.NormalTelescopeImage

namespace FrontierResearch.NormalTelescope
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j : Nat}
open NormalReturn (arr arrRen)
variable {w v u : Params P} {ψ : Nat → Nat}
variable {M N F G : Tm S} {o : S}

/-- If the original assignment is a literal sort, reach it exactly.
    Here the original assignment has an ordinary sorting. -/
theorem completeImage (r : Rules P e) (test : ClosedSpecializes P e) (d : Locals w Γ Δ)
    (y : D P Γ T (sort t)) (x : Model w Δ T s X)
    (a : R P (Δ ++ w.ctx) M X) (n : NF M) (p : Red (M.sub (lifted Δ w.sub)) m) :
    Result w Δ m T := by
  by_cases u : ∃ i, T = sort i
  · obtain ⟨i, rfl⟩ := u
    obtain ⟨_, g⟩ := hasAxiom y
    obtain ⟨v, ρ, f, h, z, k, _, b⟩ := d.cast r test x.typed ((valid a).sorts g) a
      x.nf .sort n (.red x.red)
    have j : Model v (move Δ ρ) m i f := ⟨z, k, b.trans p⟩
    exact ⟨_, _, _, _, h, j.image⟩
  · exact Image.done (X := X) ⟨a, n, x.nf, p, x.red,
      fun i h => False.elim (u ⟨i, h⟩), .inl ⟨_, x.typed⟩⟩

structure Neutral (w : Params P) (Δ : List (Tm S)) (m M X : Tm S) : Prop where
  typed : R P (Δ ++ w.ctx) M X
  nf : NF M
  head : NonLam M
  red : Red (M.sub (lifted Δ w.sub)) m

theorem Neutral.shift (x : Neutral w Δ m M X) (d : Locals w Γ Δ) (h : Later w v ρ) :
    Neutral v (move Δ ρ) m (M.ren (raised Δ ρ)) (X.ren (raised Δ ρ)) := by
  refine ⟨d.shift h x.typed, x.nf.ren _, NonLam.ren x.head _, ?_⟩
  rw [h.spec]; exact x.red

theorem Represents.castTo (i : Represents P Γ m T) (r : Rules P e) (test : ClosedSpecializes P e)
    (d : Locals w Γ Δ) (y : Model w Δ U t Y) (z : D P Γ U (sort s)) (c : Conv T U) :
    ∃ v ρ F, Later w v ρ ∧ Neutral v (move Δ ρ) m F (Y.ren (raised Δ ρ)) := by
  obtain ⟨v, ρ, M, X, h, j⟩ := i d
  obtain ⟨_, x⟩ := j.sortable z c
  have a := y.shift d h
  have q := ((Conv.red j.ty).trans c).trans (Conv.red a.red).symm
  obtain ⟨u, ψ, f, l, b, n, k, p⟩ := (d.moveTo h).cast r test x a.typed j.typed
    j.nx a.nf j.nm q
  rw [moveComp, raisedMove, ren_ren, raisedComp] at b
  rw [moveComp] at p
  exact ⟨_, _, _, h.thenDo l, b, n, k, p.trans j.subj⟩

theorem representsPair (i : Represents P Γ A (sort s))
    (j : Represents P (A :: Γ) B (sort t)) (d : Locals w Γ Δ) :
    ∃ v ρ X Y, Later w v ρ ∧ Model v (move Δ ρ) A s X ∧
      Model v (X :: move Δ ρ) B t Y := by
  obtain ⟨v, ρ, X, h, x⟩ := i.atSort d
  have a := d.moveTo h
  obtain ⟨u, ψ, Y, k, y⟩ := j.atSort (a.more x)
  have z := x.shift a k
  rw [move, moveComp] at y
  rw [moveComp] at z
  exact ⟨_, _, _, _, h.thenDo k, z, y⟩

end FrontierResearch.NormalTelescope
