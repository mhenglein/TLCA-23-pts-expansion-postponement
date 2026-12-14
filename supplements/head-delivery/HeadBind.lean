import HeadValue

/-! Dependent elimination with a normal predicate and branch. -/
namespace FrontierResearch.HeadDelivery
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

open NormalTelescope
open NormalReturn (arr arrRen)
open ContextStep (sh)
open TwinStream (Head)
variable {e p q o : S} {Z : List (Tm S)} {w v w' : Params P}
  {M N F L Q K : Tm S}

def bind (A d B f : Tm S) := app (app d (lam A B)) (lam A f)

theorem bindNF (x : NF A) (h : NF m) (u : NonLam m) (y : NF B) (i : NF f) :
    NF (bind A m B f) ∧ NonLam (bind A m B f) :=
  ⟨.app (.app h (.lam x y) u) (.lam x i) (by intro _ _ e; cases e),
    by intro _ _ e; cases e⟩

theorem askApply {d : Tm S} (h : R P Γ d (ask e A m)) (z : R P Γ Q (family e A)) :
    R P Γ (app d Q) (arr (pi A (app (sh Q) (var 0))) (app Q m)) := by
  have h' := Has.app h z
  have drop (m : Tm S) : (sh m).sub (Tm.single Q) = m := inst_ren_succ ..
  rw [inst, arrSub, cont, sub, drop, sub, sub, drop] at h'
  exact h'

theorem fresh (A B : Tm S) :
    Red (app (sh (lam A B)) (var 0)) B := by
  unfold sh
  rw [ren]
  apply Red.beta.trans
  rw [inst, sub_ren]
  have eq : (fun n => (Tm.single (var 0 : Tm S)) (under Nat.succ n)) = var := by
    funext n; cases n <;> rfl
  rw [eq, sub_id]
  exact .refl

theorem bindType {d : Tm S} (r : Rules P e)
    (x : R P Γ A (sort s)) (h : R P Γ d (ask e A m))
    (y : R P (A :: Γ) B (sort e)) (i : R P (A :: Γ) f B) :
    R P Γ (bind A d B f) (B.inst m) := by
  have t : R P Γ (lam A B) (family e A) := .abs y (familySort r x)
  have l := askApply h t
  have k : R P Γ (app d (lam A B)) (arr (pi A B) (B.inst m)) :=
    .reduce rfl l (.pi (.pi .refl (fresh A B)) (Red.beta.ren _))
  have v := Has.app k (Has.abs i (.prod x y (r.rule _)))
  rwa [inst_ren_succ] at v

theorem bindHead {d : Tm S} (h : Delivers d m) (A B f : Tm S) :
    Head (bind A d B f) (f.inst m) :=
  (h _ _).trans (.cons .root .nil)

theorem bindSub (d A B f : Tm S) (σ : Nat → Tm S) :
    (bind A d B f).sub σ = bind (A.sub σ) (d.sub σ) (B.sub (lift σ)) (f.sub (lift σ)) :=
  rfl

theorem giveSub (e : S) (A m : Tm S) (σ : Nat → Tm S) :
    (give e A m).sub σ = give e (A.sub σ) (m.sub σ) := by
  simp only [give, family, cont, arrSub, sub, sh, sub_ren_succ, lift, ren]

theorem Delivers.before {d d' : Tm S} (h : Delivers d m) (j : Head d' d) :
    Delivers d' m :=
  fun k u => ((j.left k).left u).trans (h k u)

theorem one {d : Tm S} (h : Delivers d a) (e : S) (A B f : Tm S) :
    Delivers (bind A d (ask e B (app (sh f) (var 0)))
      (give e B (app (sh f) (var 0)))) (app f a) := by
  have k := bindHead h A (ask e B (app (sh f) (var 0))) (give e B (app (sh f) (var 0)))
  have drop : (sh f).sub (Tm.single a) = f := inst_ren_succ ..
  rw [inst, giveSub, sub, drop] at k
  exact (giveDelivers e _ _).before k

end FrontierResearch.HeadDelivery
