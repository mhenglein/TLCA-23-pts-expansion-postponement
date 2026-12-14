import HeadCast

/-! A continuation is allowed to ask a question whose type depends on
the actual value. This lets an application keep a dependent codomain. -/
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


def family (e : S) (A : Tm S) := arr A (sort e)
def cont (A : Tm S) := pi (sh A) (app (var 1) (var 0))
def ask (e : S) (A m : Tm S) :=
  pi (family e A) (arr (cont A) (app (var 0) (sh m)))
def give (e : S) (A m : Tm S) :=
  lam (family e A) (lam (cont A) (app (var 0) (sh (sh m))))

theorem askSub (e : S) (A m : Tm S) (σ : Nat → Tm S) :
    (ask e A m).sub σ = ask e (A.sub σ) (m.sub σ) := by
  simp only [ask, family, cont, arrSub, sub, sh, sub_ren_succ, lift, ren]

theorem askRen (e : S) (A m : Tm S) (ρ : Nat → Nat) :
    (ask e A m).ren ρ = ask e (A.ren ρ) (m.ren ρ) := by
  simp only [ask, family, cont, arrRen, ren, sh, ren_ren, under]

theorem askRed (e : S) (x : Red A B) (u : Red m n) :
    Red (ask e A m) (ask e B n) :=
  .pi (.pi x .refl) (.pi (.pi (x.ren _) .refl)
    ((Red.app .refl (u.ren Nat.succ)).ren _))

theorem askConv (e : S) (x : Conv A B) (u : Conv m n) :
    Conv (ask e A m) (ask e B n) := by
  obtain ⟨_, h, j⟩ := x.join
  obtain ⟨_, l, k⟩ := u.join
  exact (Conv.red (askRed e h l)).trans (.symm (.red (askRed e j k)))

theorem familySort (r : Rules P e) (x : R P Γ A (sort s)) :
    R P Γ (family e A) (sort e) :=
  .prod x ((valid x).extend x |>.sorts r.ax) (r.rule _)

theorem contSort (r : Rules P e) (x : R P Γ A (sort s)) :
    R P (family e A :: Γ) (cont A) (sort e) := by
  have z := familySort r x
  have a := Has.wk x z
  exact .prod a (.app (B := sort e) (.wk (.start z) a) (.start a)) (r.rule _)

theorem askSort (r : Rules P e) (x : R P Γ A (sort s)) (a : R P Γ m A) :
    R P Γ (ask e A m) (sort e) := by
  have z := familySort r x
  have h : R P (family e A :: Γ) (app (var 0) (sh m)) (sort e) :=
    .app (B := sort e) (.start z) (.wk a z)
  have c := contSort r x
  exact .prod z (.prod c (.wk h c) (r.rule _)) (r.rule _)

theorem giveType (r : Rules P e) (x : R P Γ A (sort s)) (a : R P Γ m A) :
    R P Γ (give e A m) (ask e A m) := by
  have c := contSort r x
  have z := familySort r x
  have v := Has.app (Has.start c) (Has.wk (Has.wk a z) c)
  obtain ⟨_, q⟩ := codomain (askSort r x a)
  exact .abs (.abs v q) (askSort r x a)

theorem askNF (e : S) (x : NF A) (n : NF m) : NF (ask e A m) :=
  .pi (.pi x .sort)
    (.pi (.pi (x.ren _) (.app .var .var (by intro _ _ k; cases k)))
      ((NF.app .var (n.ren Nat.succ) (by intro _ _ k; cases k)).ren _))

theorem giveNF (e : S) (x : NF A) (n : NF m) : NF (give e A m) :=
  .lam (.pi x .sort)
    (.lam (.pi (x.ren _) (.app .var .var (by intro _ _ k; cases k)))
      (.app .var ((n.ren _).ren _) (by intro _ _ k; cases k)))

def Delivers (d m : Tm S) := ∀ Q K, Head (app (app d Q) K) (app K m)

theorem giveDelivers (e : S) (A m : Tm S) : Delivers (give e A m) m := by
  intro Q K
  apply Head.cons (.left .root)
  have drop (a : Tm S) : (sh m).sub (Tm.single a) = m := inst_ren_succ ..
  unfold inst
  rw [sub, sub, sh, sub_ren_succ, drop]
  apply Head.cons .root
  change Head ((app (var 0) (sh m)).inst K) (app K m)
  rw [inst, sub, drop]
  exact .nil

end FrontierResearch.HeadDelivery
