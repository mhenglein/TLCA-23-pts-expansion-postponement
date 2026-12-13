import FrontierResearch.ExtraArgument.Literal.Seed

namespace FrontierResearch.ExtraArgument.Literal
open Tm
open PairWitness (up)

private def pair (x y : Term) : Nat → Term
  | 0 => y
  | 1 => x
  | n+2 => var n

private theorem two (A B t x y : Term) :
    Red (a2 (lam A (lam B t)) x y) (t.sub (pair x y)) := by
  refine .trans (.app .beta .refl) (.trans .beta ?_)
  change Red ((t.sub (lift (single x))).inst y) _
  have e : (fun n => (lift (single x) n).sub (single y)) = pair x y := by
    funext i
    cases i with
    | zero => rfl
    | succ i =>
      rw [lift, ← inst, inst_ren_succ]
      cases i <;> rfl
  rw [inst, sub_sub, e]
  exact .refl

private theorem cancel (w x y : Term) : (twice w).sub (pair x y) = w := by
  unfold twice up
  rw [sub_ren, sub_ren]
  exact sub_id _

private theorem shifted (w x y : Term) :
    Red (a2 (plus w) x y) (a2 w (d x) (d' x y)) := by
  refine .trans (two _ _ _ _ _) ?_
  change Red (a2 ((twice w).sub (pair x y)) (d x) (d' x y)) _
  rw [cancel]
  exact .refl

private theorem stepped (w x y : Term) :
    Red (a2 (step w) x y) (a2 w (plus x) (plus y)) := by
  refine .trans (two _ _ _ _ _) ?_
  change Red (a2 ((twice w).sub (pair x y)) (plus x) (plus y)) _
  rw [cancel]
  exact .refl

private theorem first (j i : Nat) (hj : j = 1 ∨ j = 0) (p b h g : Term) :
    Red (a4 (C j i) p b h g) (a4 (if j = 1 then h else g) omega omega' (plus h) (plus g)) := by
  induction i generalizing p b with
  | zero =>
    rcases hj with rfl | rfl <;>
      exact .trans (.app (.app (two _ _ _ _ _) .refl) .refl) (two _ _ _ _ _)
  | succ i ih => exact .trans (.app (.app (stepped _ p b) .refl) .refl) (ih _ _)

def out (j : Nat) (T B : Term) : Term := if j = 1 then node T B else a2 (var 0) T B

private theorem nodeSub (A B : Term) (σ : Nat → Term) :
    (node A B).sub σ = node (A.sub σ) (B.sub σ) := by
  simp only [node, sub, up, sub_ren_succ, lift]

private theorem second (j i : Nat) (hj : j = 1 ∨ j = 0) (x y u v c b : Term) :
    Red (a6 (H j i) x y u v c b)
      (out j (run c u v c b) (run b u v c b)) := by
  induction i generalizing x y with
  | zero =>
    rcases hj with rfl | rfl <;>
      refine .trans (.app (.app (.app (.app (two _ _ _ _ _) .refl) .refl) .refl) .refl)
        (.trans (.app (.app (two _ _ _ _ _) .refl) .refl) (.trans (two _ _ _ _ _) ?_))
    · simp only [if_true, nodeSub]
      change Red (node (run c ((twice u).sub (pair c b)) ((twice v).sub (pair c b)) c b)
        (run b ((twice u).sub (pair c b)) ((twice v).sub (pair c b)) c b)) _
      rw [cancel, cancel]
      exact .refl
    · change Red (a2 (var 0) (run c ((twice u).sub (pair c b)) ((twice v).sub (pair c b)) c b)
        (run b ((twice u).sub (pair c b)) ((twice v).sub (pair c b)) c b)) _
      rw [cancel, cancel]
      exact .refl
  | succ i ih =>
    exact .trans (.app (.app (.app (.app (shifted _ x y) .refl) .refl) .refl) .refl) (ih _ _)

theorem unfoldStage (j i : Nat) (hj : j = 1 ∨ j = 0) :
    Red (stage j i) (out j (stage 1 (i+1)) (stage 0 (i+1))) := by
  refine .trans (.app (.app (first j i hj delta delta' (H 1 i) (H 0 i)) .refl) .refl) ?_
  rcases hj with rfl | rfl <;> exact second _ _ (by simp) _ _ _ _ _ _

end FrontierResearch.ExtraArgument.Literal
