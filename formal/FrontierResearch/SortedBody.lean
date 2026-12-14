import FrontierResearch.CompatibleSubstitutions.FixedBody
import FrontierResearch.NormalIdentity

namespace FrontierResearch.SortedBody
open Tm Regular BareResult CompatibleSubstitutions
open PairWitness (nodes)
open HeadCall (Recover)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {I J a b T : Tm S} {s : S}

/-- No conditions on the types of the intermediate subjects or the syntax of a. -/
theorem plan (d : R P Γ b T) (h : Bare b) (E : Nat → Prop) : Plan P E Γ b T := by
  induction d generalizing E with
  | ax r => exact .ax r
  | start x => exact .start x
  | @wk _ m _ _ _ _ x i _ =>
    have k := h.rename Nat.pred
    rw [Thin.lower] at k
    exact .wk (i k _) x
  | prod _ _ r i j =>
    cases h with
    | prod x y => exact .prod (i x _) (j y _) r
  | app _ _ i j =>
    cases h with
    | app x y => exact .app (i x _) (j y _)
  | abs => cases h
  | conv bad => cases bad
  | reduce _ _ r i => exact .reduce (i h _) r

theorem bare (d : R P (I :: Γ) b (sort s)) (h : Bare b)
    (y : R P Γ a J) (l : Red I J) : R P Γ (b.inst a) (sort s) :=
  Repair.exactSort (OneHead.plug (plan d h older) y l)

private theorem pos (m : Tm S) : 0 < nodes m := by
  cases m <;> simp [nodes] <;> omega

private theorem leaf (h : nodes b < 3) : Bare b := by
  cases b with
  | var => exact .var
  | sort => exact .sort
  | app f x | pi f x | lam f x =>
    have := pos f
    have := pos x
    simp only [nodes] at h
    omega

/-- Count the body before substitution, including both children of each binder. -/
theorem smaller (d : R P (I :: Γ) b (sort s)) (y : R P Γ a J)
    (l : Red I J) (h : nodes b < 5) : R P Γ (b.inst a) (sort s) := by
  apply bare d _ y l
  cases b with
  | var => exact .var
  | sort => exact .sort
  | lam => exact (SortPaths.noLambda (Subject.sound d)).elim
  | app f x | pi f x =>
    have := pos f
    have := pos x
    simp only [nodes] at h
    constructor <;> exact leaf (by omega)

/-- The full historical conclusion implies exact sorting for any body. -/
theorem ofEP (ep : EP P) (d : R P (I :: Γ) b (sort s)) (y : R P Γ a J)
    (l : Red I J) : R P Γ (b.inst a) (sort s) :=
  Repair.exactSort (Repair.drop (ep _ _ _ (RootSubst.ordinary d y (.red l))))

end FrontierResearch.SortedBody
