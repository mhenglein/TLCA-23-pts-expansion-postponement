import FrontierResearch.NormalLossRounds

namespace FrontierResearch.NormalLoss
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
open NormalTelescope (Rules Tel tail dummy dummySort anywhere)
open SingleChange (SomeSort)
open TwoActual (Input Seed)
open ClosedReturn (H)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p q t : S}
  {A X T U W E f g c a d m n z : Tm S} {σ : Nat → Tm S} {i j k l : Nat}

theorem joinedTail (A : Tm S) (Z : List (Tm S)) (σ : Nat → Tm S) :
    tail (joined (A :: Z) σ) = joined Z (tail σ) := by
  funext i
  simp [joined, NormalTelescope.tail]

theorem joinedZero (A : Tm S) (Z : List (Tm S)) (σ : Nat → Tm S) :
    joined (A :: Z) σ 0 = σ 0 := by simp [joined]

theorem joinedBound {mode} (d : Has P mode Z m T) (σ : Nat → Tm S) :
    m.sub (joined Z σ) = m.sub σ :=
  NormalTelescope.scope d _ _ (by intro i l; simp [joined, l])

theorem inputPrefix (v : Input P e (A :: Z) E σ) :
    Input P e Z (pi A E) (tail σ) := by
  cases v.tel with
  | cons z n a =>
    exact ⟨v.rules, z, .prod a v.typed (v.rules.rule _), .pi n v.normal, v.args.older⟩

theorem inputDummy (v : Input P e Z E σ) : Input P e Z (dummy e E) σ :=
  ⟨v.rules, v.tel, dummySort v.rules v.typed, .pi .sort (v.normal.ren _), v.args⟩

def PrefixSorted (P : Spec S) (A E : Tm S) (σ : Nat → Tm S) :=
  SomeSort P [] ((pi A E).sub (tail σ))

theorem extract (v : Input P e (A :: Z) E σ) (p : PrefixSorted P A E σ) :
    ∃ X U q t, Red (A.sub (tail σ)) X ∧ Red (E.sub (lift (tail σ))) U ∧
      R P [] X (sort q) ∧ R P [X] U (sort t) ∧
      ∃ W, R P [] (σ 0) W ∧ Conv W X := by
  obtain ⟨_, _, k, y⟩ := p
  rw [sub] at k
  obtain ⟨X, U, rfl, l, g⟩ := k.pi_inv
  obtain ⟨_, x⟩ := domain y
  obtain ⟨_, z⟩ := codomain y
  obtain ⟨_, a, c⟩ := v.args.get .zero
  rw [sub_ren] at c
  exact ⟨_, _, _, _, l, g, x, z, _, a, c.trans (.red l)⟩

def hide (e : S) (A E f : Tm S) :=
  app (app f (pi A (sort e))) (lam A (dummy e E))

def short (e : S) (Z : List (Tm S)) (A E : Tm S) :=
  app (sh (hide e A E (var Z.length))) (var 0)

theorem hideTyped (r : Rules P e) (x : R P Γ f (H e)) (a : R P Γ A (sort p))
    (u : R P (A :: Γ) E (sort q)) : R P Γ (hide e A E f) (pi A (sort e)) := by
  have h := Has.prod a ((valid u).sorts r.ax) (r.rule _)
  exact ClosedReturn.applyId x h (.abs (dummySort r u) h)

theorem hideNF (n : NF A) (w : NF E) (e : S) (i : Nat) :
    NF (hide e A E (var i)) ∧ NonLam (hide e A E (var i)) :=
  ⟨.app (.app .var (.pi n .sort) (by intro _ _ h; cases h))
    (.lam n (.pi .sort (w.ren _))) (by intro _ _ h; cases h), by intro _ _ h; cases h⟩

theorem shortFormal (v : Input P e (A :: Z) E σ) :
    R P ((A :: Z) ++ [H e]) (short e Z A E) (sort e) ∧ NF (short e Z A E) := by
  cases v.tel with
  | cons z n a =>
    have w := Tel.nil.valid.extend v.h
    have d := SingleChange.concat z.valid w
    have l : Lookup (Z ++ [H e]) Z.length (H e) :=
      SingleChange.beforeVars v.h (SingleChange.firstVar v.h []) Z
    have g := SingleChange.longer d a
    have u := SingleChange.longer (SingleChange.concat v.tel.valid w) v.typed
    have q := hideTyped v.rules (d.vars l) g u
    obtain ⟨j, k⟩ := hideNF n v.normal e Z.length
    exact ⟨ActualIdentity.applyLast g q, .app (j.ren _) .var (k.ren _)⟩

theorem hideSub (A E f : Tm S) (e : S) (σ : Nat → Tm S) :
    (hide e A E f).sub σ = hide e (A.sub σ) (E.sub (lift σ)) (f.sub σ) := by
  simp only [hide, dummy, NormalTelescope.arrSub, sub]

theorem shortJoined (v : Input P e (A :: Z) E σ) :
    (short e Z A E).sub (joined (A :: Z) σ) =
      app (hide e (A.sub (tail σ)) (E.sub (lift (tail σ))) (var 0)) (σ 0) := by
  have u := joinedBound (inputPrefix v).typed (tail σ)
  rw [sub, sub] at u
  rw [short, sh, sub, sub_ren, sub, joinedZero]
  change app ((hide e A E (var Z.length)).sub (tail (joined (A :: Z) σ))) _ = _
  rw [joinedTail, hideSub, sub, (Tm.pi.inj u).1, (Tm.pi.inj u).2]
  simp [joined]

theorem shortSorted (v : Input P e (A :: Z) E σ) (p : PrefixSorted P A E σ) :
    SomeSort P [H e] ((short e Z A E).sub (joined (A :: Z) σ)) := by
  obtain ⟨X, U, _, _, l, g, x, z, _, a, c⟩ := extract v p
  have w := Tel.nil.valid.extend v.h
  have y := hideTyped v.rules (w.vars (SingleChange.firstVar v.h [])) (anywhere x w)
    (SingleChange.longer (SingleChange.concat (valid z) w) z)
  rw [shortJoined v]
  exact ⟨_, e, .app (.app (.app .refl (.pi l .refl))
    (.lam l (.pi .refl (g.ren _)))) .refl, NormalTelescope.applyConv y (anywhere a w) c⟩

theorem shortSeed (v : Input P e (A :: Z) E σ) (p : PrefixSorted P A E σ) :
    Seed P e (openQ e (A :: Z) (short e Z A E) σ) :=
  ready v (shortFormal v).1 (shortFormal v).2 (shortSorted v p)

end FrontierResearch.NormalLoss
