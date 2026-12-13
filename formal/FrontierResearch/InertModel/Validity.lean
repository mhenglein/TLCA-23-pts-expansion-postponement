import FrontierResearch.InertModel.Eval

namespace FrontierResearch.InertModel
open Tm Regular Root Spines
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)} {ρ τ : Nat → Nat}
  {T A B m n f a : Tm S} {e : Values S} {v : Value S}

theorem applyConv (c : Conv m n) (a : Tm S) : Conv (app m a) (app n a) := by
  obtain ⟨_,d,g⟩ := c.join
  exact .trans (.red (.app d .refl)) (.symm (.red (.app g .refl)))

theorem appType (A B : Tm S) (e : Values S) (ρ : Nat → Nat) :
    ((pi A B).sub (raw e)).ren ρ =
    pi ((A.sub (raw e)).ren ρ) (B.sub (lift (raw (moved e ρ)))) := by
  rw [ren_sub, ren_sub]; rfl

theorem validEval (T : Tm S) (h : Sound P e) : Candidate P (eval P T e) := by
  induction T generalizing e with
  | var i => exact h i
  | sort | app | lam => exact fullOK _ _
  | pi A B i j =>
    rw [eval]
    constructor
    · intro ρ Δ m u; exact u.1
    · intro ρ Δ m k g
      refine ⟨g, ?_⟩
      intro Ξ τ w v l _ d
      have b : Handles P Ξ (m.ren τ) ((((pi A B).sub (raw e)).ren ρ).ren τ) := moveH g w
      rw [ren_ren, appType] at b
      have x : Handles P Ξ v.tm ((eval P A e).tm.ren (τ ∘ ρ)) := (i h).handle d
      rw [underlying] at x
      obtain ⟨st,r⟩ := neutralStep (moveN k τ) b x
      apply (j ((h.shift (τ ∘ ρ)).added l)).neutral st
      rw [underlying, renId]
      rw [plug] at r
      exact r
    · intro ρ Δ m n g c
      refine ⟨changeM g.1 c, ?_⟩
      intro Ξ τ w v l t u
      exact (j ((h.shift (τ ∘ ρ)).added l)).convert (g.2 w v l t u)
        (applyConv (convRen c τ) _)
    · intro ρ Δ m Ξ τ g w
      refine ⟨?_, ?_⟩
      · have b : Handles P Ξ (m.ren τ) ((((pi A B).sub (raw e)).ren ρ).ren τ) := moveH g.1 w
        rw [ren_ren] at b
        exact @b
      · intro Θ κ r v l t u
        rw [ren_ren]
        exact g.2 (follow w r) v l t u

abbrev Member (P : Spec S) (e : Values S) (Δ : List (Tm S)) (m T : Tm S) :=
  (eval P T e).mem id Δ m

theorem Member.handle (g : Member P e Δ m T) (h : Sound P e) :
    Handles P Δ m (T.sub (raw e)) := by
  have a : Handles P Δ m ((eval P T e).tm.ren id) := (validEval T h).handle g
  rw [underlying, renId] at a
  exact @a

theorem Member.future (g : Member P e Δ m T) (h : Sound P e) (w : Future P Δ Ξ ρ) :
    Member P (moved e ρ) Ξ (m.ren ρ) T := by
  rw [Member, after]
  exact (validEval T h).future g w

theorem Member.neutral (h : Sound P e) (k : Stuck m) (g : Handles P Δ m (T.sub (raw e))) :
    Member P e Δ m T := by
  apply (validEval T h).neutral k
  rw [underlying, renId]
  exact g

/-- At an actual application we choose the interpretation of the
    argument as a type. No recursive call at B[a] is needed. -/
theorem Member.apply (ok : Valid P .only Δ) (h : Sound P e) (g : Member P e Δ f (pi A B))
    (d : D P Δ (a.sub (raw e)) (A.sub (raw e))) (u : Member P e Δ (a.sub (raw e)) A) :
    Member P e Δ (app f (a.sub (raw e))) (B.inst a) := by
  rw [Member, instanceOf]
  rw [Member, eval] at g
  have r := g.2 (same ok) (eval P a e) (validEval a h)
  simp only [Function.comp_id, renId, underlying, once] at r
  exact r d u

end FrontierResearch.InertModel
