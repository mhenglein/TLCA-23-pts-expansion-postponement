import FrontierResearch.PrincipalSupplySelect

namespace FrontierResearch.PrincipalSupply
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open NormalTelescope (Params Rules Tel prod Model move lifted represent ClosedSpecializes)
open PrefixCalls (Walk)
open SingleChange (tag SomeSort)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p q s t o : S}
  {A B X Y T F M f g b a d m n z : Tm S} {ρ : Nat → Nat} {i j k l : Nat} {w v : Params P}

theorem recover (r : Rules P e) (test : ClosedSpecializes P e) (z : Tel P Γ)
    (d : Model w Γ T t X) (y : R P (Γ ++ w.ctx) M X) (b : NF M)
    (h : Walk 0 (M.sub (lifted Γ w.sub)) m) (n : NF m) : Found P Γ m T := by
  have p := (localsOf z w).pack r (write r y d.typed)
  have v : NF (tag e X M) := .pi (NormalTelescope.checkNF e d.nf)
    (.app .var ((NF.lam NF.sort (b.ren _)).ren _) (by intro _ _ eq; cases eq))
  have g : SomeSort P [] ((prod Γ (tag e X M)).sub w.sub) :=
    test w.tel p (z.normalProd v) w.args
  rw [ActualIdentity.prodSub z.valid, ActualIdentity.tagSub] at g
  have a := SingleChange.unpackClosed z.valid g
  exact (read r z.valid n (project (tagWalk h) a)).change (.red d.red)

theorem application (r : Rules P e) (test : ClosedSpecializes P e) (z : Tel P Γ)
    (x : D P Γ A (sort s)) (y : D P (A :: Γ) B (sort t)) (g : P.rule s t o)
    (nf : NF f) (na : NF a) (l : NonLam f)
    (h : Found P Γ f (pi A B)) (u : Found P Γ a A) : Found P Γ (app f a) (B.inst a) := by
  obtain ⟨w, X, Y, p, q⟩ := choose r test z x y
  obtain ⟨v, ρ, F, i, j⟩ := select r z nf h (p.product q g)
  have a' := modelUp z p i
  have b' := q.shift ((localsOf z w).more p) i
  rw [move, fixedMove z] at b'
  obtain ⟨_, _, _, k, m⟩ := select r z na u a'
  have t' := b'.shift ((localsOf z v).more a') k
  rw [move, fixedMove z] at t'
  have op := j.upward z k
  have arg : NormalTelescope.Neutral _ Γ a _ _ :=
    ⟨m.typed, m.nf, m.head, m.back.red⟩
  exact recover r test z (t'.instantiateArg arg) (.app op.typed m.typed)
    (.app op.nf m.nf op.head) ((top op.back).app (top m.back)) (.app nf na l)

theorem abstraction (r : Rules P e) (test : ClosedSpecializes P e) (z : Tel P Γ)
    (x : R P Γ A (sort s)) (y : D P (A :: Γ) B (sort t)) (g : P.rule s t o)
    (n : NF A) (l : NF b) (h : Found P (A :: Γ) b B) :
    Found P Γ (lam A b) (pi A B) := by
  have a := Tel.cons z n x
  obtain ⟨w, _, _, _, u⟩ := NormalTelescope.Represents.atSort (represent r test y)
    (localsOf a (NormalTelescope.emptyParams P))
  rw [fixedMove a] at u
  obtain ⟨v, ρ, _, j, k⟩ := select r a l h u
  have q : Model v Γ A s A :=
    ⟨SingleChange.longer (SingleChange.concat z.valid v.tel.valid) x,
      n, by rw [ActualIdentity.bound x]; exact .refl⟩
  have p := q.product (modelUp a u j) g
  apply recover r test z p (.abs k.typed p.typed) (.lam n k.nf) _ (.lam n l)
  rw [sub, ActualIdentity.bound x]
  exact .lam .nil k.back

end FrontierResearch.PrincipalSupply
