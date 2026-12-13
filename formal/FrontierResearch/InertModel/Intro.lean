import FrontierResearch.InertModel.Apply

namespace FrontierResearch.InertModel
open Tm Regular Root Spines RuleRoute FamilyRoute Uniqueness
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {s : S} {K : Class P}
  {T A B X Y f a : Tm S} {w r : World P}

/-- A future inert representative requires all actual arguments at its
    domain, with any admissible meaning assigned to the new name. -/
theorem atProduct (k : Model K) (p : D P w.src A (sort s))
    (h : Handles P w.tgt f ((pi A B).sub (raw w.env)))
    (g : Applies K w f A B) (b : Cold P w.src (pi A B) T) :
    Member P w.env w.tgt f T := by
  obtain ⟨X,Y,rfl,x,y⟩ := b.parts
  rw [Member,eval]
  refine ⟨?_,?_⟩
  · rw [renId]
    exact changeH h (convSub b.1 _)
  intro Δ τ z v c d m
  let l : Later w (shift w z) id τ := shiftLater z
  have u := g.move l
  have i := x.move l
  simp only [renId, show under id = id from by funext j; cases j <;> rfl] at u i
  have t : D P Δ v.tm (X.sub (raw (moved w.env τ))) := by
    rw [ren_sub] at d; exact d
  have a : Member P (moved w.env τ) Δ v.tm X := by
    rw [Member,after]; exact m
  exact realize k (w := shift w z) p u i y v c t a

/-- Closure at a product, even if there is a second, inert sorting.
    The argument premise refers only to ordinary abstract applications. -/
theorem Model.product (k : Model K) (p : D P w.src (pi A B) (sort s))
    (h : Handles P w.tgt f ((pi A B).sub (raw w.env)))
    (g : Applies K w f A B) : K ⟨w,f,pi A B⟩ := by
  obtain ⟨_,a⟩ := domain p
  refine k.mpr ⟨⟨.inl ⟨_,_,.red .refl,p⟩,h,?_⟩,?_⟩
  · intro r ρ τ l T b
    refine atProduct k (l.abs a) ?_ (g.move l) b
    change Handles P _ _ (((pi A B).ren ρ).sub (raw r.env))
    rw [l.rawEq]
    exact moveH h l.act
  · intro y z call u
    cases call with
    | @mk _ r ρ τ _ n _ X Y d _ l _ c _ t _ v =>
      obtain ⟨x,e⟩ := piParts (show Conv (pi (A.ren ρ) (B.ren (under ρ))) (pi X Y) from t)
      have actual := Has.conv rfl v (l.abs a) x.symm
      have pass := k.change u (.red .refl) x.symm
      exact k.change (g l actual pass) (applyConv c _) (convSub e (single d))

/-- Only an empty test is possible for the literal sort, including a
    sort with no successor. -/
theorem Model.sort (k : Model K) (m : Tm S) (s : S)
    (h : Handles P w.tgt m (Tm.sort s)) : K ⟨w,m,Tm.sort s⟩ := by
  refine k.mpr ⟨⟨.inr ⟨s,.red .refl⟩,h,?_⟩,?_⟩
  · intro r ρ τ l X b
    have e : Red (Tm.sort s) X := b.down
    cases e.fromSort
    intro _ u
    exact moveH h l.act u
  · intro y z call
    cases call with
    | mk _ _ _ _ c _ _ =>
      obtain ⟨_,e,u⟩ := c.join
      obtain ⟨_,_,rfl,_⟩ := u.pi_inv
      cases e.fromSort

end FrontierResearch.InertModel
