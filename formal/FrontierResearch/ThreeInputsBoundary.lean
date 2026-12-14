import FrontierResearch.ThreeInputsShort

namespace FrontierResearch.ThreeInputs
open Tm Regular
open ContextStep (sh)
open ExtraArgument.Fixed (NF NonLam)
open ClosedReturn (H identity)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p q s t : S} {A L X T : Tm S}
  {u v a b c d f g h n w x y z : Tm S} {i j k l : Nat}

theorem twoEnd (h : R P (H e :: Γ) (app (app (var 0) A) (sh f)) (sort s))
    (u : NF f) (t : Red ((app (app (var 0) A) (sh f)).inst (identity e)) n)
    (v : NF n) : R P Γ n (sort s) := by
  have z : Red ((app (app (var 0) A) (sh f)).inst (identity e)) f := by
    change Red (app (app (identity e) (A.inst (identity e))) ((f.ren Nat.succ).inst _)) _
    rw [inst_ren_succ]
    exact .trans (.app .beta .refl) .beta
  cases u.frozen (v.down ((Conv.red z).symm.trans (.red t)))
  exact twoSort h

theorem direct (v : NF A) (y : R P Γ (app (lam A c) b) T) :
    R P Γ (c.inst b) T := by
  obtain ⟨_, _, f, a, t⟩ := Pair.appInv y
  obtain ⟨_, _, k, x, _⟩ := Repair.generation f
  obtain ⟨_, _, eq, j, l⟩ := k.pi_inv
  cases eq
  cases v.frozen j
  exact .reduce rfl (instantiate x a) ((l.sub (single b)).trans t)

theorem passive (v : NF c) (u : NF b) (h : ¬ Demand.Uses 0 c) :
    NF (c.inst b) := by
  apply NormalTelescope.passiveAt v
  · rintro (_ | i)
    · exact u
    · exact .var
  · rintro (_ | i) k
    · exact (h k).elim
    · intro _ _ eq; cases eq

theorem bothLambdas (h : R P Γ (app f b) (sort s)) (y : NF f) (z : NF b)
    (k : Red (app f b) n) (v : NF n) (l : ¬ R P Γ n (sort s)) :
    ∃ L c X d, f = lam L c ∧ b = lam X d ∧ Demand.Uses 0 c ∧
      R P Γ (c.inst b) (sort s) ∧ Red (c.inst b) n ∧ ¬ NF (c.inst b) := by
  have p : ¬ NonLam f := by
    intro g
    cases (NF.app y z g).frozen k
    exact l h
  have a : ∃ L c, f = lam L c := by
    cases f with
    | lam => exact ⟨_, _, rfl⟩
    | _ => exact (p (by intro _ _ eq; cases eq)).elim
  obtain ⟨L, c, rfl⟩ := a
  cases y with
  | lam g w =>
    have q : Red (c.inst b) n := v.down ((Conv.red (Red.beta (A := L))).symm.trans (.red k))
    have d := direct g h
    have t : ¬ NF (c.inst b) := fun nf => l ((nf.frozen q).symm ▸ d)
    have hit : Demand.Uses 0 c := Classical.byContradiction fun e => t (passive w z e)
    have bLam : ∃ X a, b = lam X a := by
      cases b with
      | lam => exact ⟨_, _, rfl⟩
      | _ => exact (t (w.inst z (by intro _ _ eq; cases eq))).elim
    obtain ⟨_, _, eq⟩ := bLam
    exact ⟨_, _, _, _, rfl, eq, hit, d, q, t⟩

theorem threeEnd (h : R P (H e :: Γ) (spine (var 0) A (sh f) (sh b)) (sort s))
    (y : NF f) (z : NF b)
    (t : Red ((spine (var 0) A (sh f) (sh b)).inst (identity e)) n)
    (v : NF n) (l : ¬ R P Γ n (sort s)) :
    ∃ L c X d, f = lam L c ∧ b = lam X d ∧ Demand.Uses 0 c ∧
      R P Γ (c.inst b) (sort s) ∧ Red (c.inst b) n ∧ ¬ NF (c.inst b) := by
  have g : Red ((spine (var 0) A (sh f) (sh b)).inst (identity e)) (app f b) := by
    change Red (spine (identity e) (A.inst (identity e))
      ((f.ren Nat.succ).inst _) ((b.ren Nat.succ).inst _)) _
    rw [inst_ren_succ, inst_ren_succ]
    exact (first _ _ _ _).red
  exact bothLambdas (threeSort h) y z (v.down ((Conv.red g).symm.trans (.red t))) v l

end FrontierResearch.ThreeInputs
