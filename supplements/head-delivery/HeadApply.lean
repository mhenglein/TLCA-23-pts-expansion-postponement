import HeadBind

/-! Combine two independent programs without reducing inside the
delivered application, even in a dependent product. -/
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

variable {d g : Tm S}

def right (e : S) (A B d f : Tm S) :=
  bind A d (ask e B (app (sh f) (var 0))) (give e B (app (sh f) (var 0)))

theorem rightSub (e : S) (A B d f : Tm S) (σ : Nat → Tm S) :
    (right e A B d f).sub σ =
      right e (A.sub σ) (B.sub (lift σ)) (d.sub σ) (f.sub σ) := by
  simp only [right, bindSub, askSub, giveSub, sub, sh, sub_ren_succ, lift]

theorem rightNF (e : S) (x : NF A) (y : NF B) (h : NF d) (k : NonLam d)
    (u : NF f) (l : NonLam f) : NF (right e A B d f) := by
  have v : NF (app (sh f) (var 0)) := .app (u.ren _) .var (NonLam.ren l _)
  exact (bindNF x h k (askNF e y v) (giveNF e y v)).1

theorem rightType (r : Rules P e) (x : R P Γ A (sort s)) (y : R P (A :: Γ) B (sort t))
    (h : R P Γ d (ask e A a)) (j : R P Γ f (pi A B)) :
    R P Γ (right e A B d f) (ask e (B.inst a) (app f a)) := by
  have u := ContextInput.fresh x j
  have b := bindType r x h (askSort r y u) (giveType r y u)
  have drop : (sh f).sub (Tm.single a) = f := inst_ren_succ ..
  rw [inst, askSub, sub, drop] at b
  exact b

def combine (e : S) (A B a g d : Tm S) :=
  bind (pi A B) g (ask e (sh (B.inst a)) (app (var 0) (sh a)))
    (right e (sh A) (B.ren (under Nat.succ)) (sh d) (var 0))

theorem combineNF (e : S) (x : NF A) (y : NF B) (u : NF a) (l : NonLam a)
    (k : NF g) (z : NonLam g) (h : NF d) (j : NonLam d) :
    NF (combine e A B a g d) ∧ NonLam (combine e A B a g d) := by
  have v : NF (app (var 0) (sh a)) := .app .var (u.ren _) (by intro _ _ k; cases k)
  exact bindNF (.pi x y) k z (askNF e ((y.inst u l).ren _) v)
    (rightNF e (x.ren _) (y.ren _) (h.ren _) (NonLam.ren j _) .var (by intro _ _ k; cases k))

theorem combineType (r : Rules P e) (x : R P Γ A (sort s)) (y : R P (A :: Γ) B (sort t))
    (rule : P.rule s t o) (u : R P Γ a A)
    (k : R P Γ g (ask e (pi A B) f)) (h : R P Γ d (ask e A a)) :
    R P Γ (combine e A B a g d) (ask e (B.inst a) (app f a)) := by
  have w := Has.prod x y rule
  have l := Has.wk h w
  rw [askRen] at l
  have i := rightType r (.wk x w) (below y w) l (.start w)
  rw [← ren_inst] at i
  have q := Has.app (Has.start w) (Has.wk u w)
  rw [← ren_inst] at q
  have b := bindType r w k (askSort r (.wk (instantiate y u) w) q) i
  have drop (n : Tm S) : (sh n).sub (Tm.single f) = n := inst_ren_succ ..
  unfold inst at b
  rw [askSub, sub, drop, drop] at b
  exact b

theorem combineHead (e : S) (A B M : Tm S)
    (k : Delivers (g.sub σ) f) (h : Delivers (d.sub σ) a) :
    Delivers ((combine e A B M g d).sub σ) (app f a) := by
  unfold combine
  rw [bindSub]
  apply Delivers.before _ (bindHead k _ _ _)
  have drop (n : Tm S) :
      ((sh n).sub (lift σ)).sub (Tm.single f) = n.sub σ := by
    rw [sh, sub_ren_succ]
    exact inst_ren_succ ..
  rw [inst, rightSub, rightSub, drop, drop, sub, lift, sub, Tm.single]
  exact one h e _ _ _

end FrontierResearch.HeadDelivery
