import FrontierResearch.DomainDescentOrigin

namespace FrontierResearch.DomainDescent
open Tm Regular
open ContextStep (sh)
open NormalTelescope (prod abs)
open ExtraArgument.Fixed (NF)
open ResidualCall (From)
open ActualIdentity (Cut applyLast)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z : List (Tm S)} {e p q t : S} {A X T V E G : Tm S}
  {u v a b f g h m n r w x y z : Tm S} {i j k l : Nat}

inductive Line (P : Spec S) (e : S) (Z : List (Tm S)) (E : Tm S)
    (Γ : List (Tm S)) (T : Tm S) : Tm S → Tm S → Prop
  | done {b : _} : R P Γ b T → NF b → Line P e Z E Γ T b b
  | cons {m n b : _} : R P Γ m T → Cut m n → Tracked P e Z E Γ m n →
      Line P e Z E Γ T n b → Line P e Z E Γ T m b

theorem Line.after (h : Line P e Z E Γ T m b) (u : Erasing.One m n) :
    Tracked P e Z E Γ m n ∧ Line P e Z E Γ T n b := by
  cases h with
  | done _ x => exact (ActualIdentity.noStep x u).elim
  | cons _ k t g => cases k.unique u; exact ⟨t, g⟩

theorem Line.atStep (h : Line P e Z E Γ T m b) (r : Red m X) (u : Cut X V) :
    Tracked P e Z E Γ X V :=
  ((Erasing.iterate (G := fun z => Line P e Z E Γ T z b)
    (fun j t => (t.after j).2) r h).after u.one).1

theorem Tracked.wk (g : Tracked P e Z E Γ m n) (x : R P Γ m T) (y : R P Γ A (sort p)) :
    Tracked P e Z E (A :: Γ) (sh m) (sh n) := by
  obtain ⟨_, h, k⟩ := g
  refine ⟨_, h, ?_⟩
  simp only [sh, ren_as_sub]
  apply k.sub (Subject.sound x)
  have a := Subject.sound y
  refine ⟨(valid a).extend a, ?_⟩
  intro i X l
  rw [← ren_as_sub]
  exact .wk ((valid a).vars l) a

theorem Line.last (h : Line P e Z E Γ (pi A T) m (lam A b))
    (x : R P Γ A (sort p)) (u : R P (A :: Γ) b T)
    (z : Z = Δ ++ A :: Γ) (v : b = abs Δ E) (l : T = prod Δ (sort e)) :
    Line P e Z E (A :: Γ) T (app (sh m) (var 0)) b := by
  generalize eq : lam A b = f at h
  induction h with
  | done w t =>
    cases eq
    cases t with
    | lam a n =>
      have j := applyLast x w
      have g := Cut.root (i := 0) (a.ren Nat.succ) (n.ren (under Nat.succ))
      rw [ContextStep.cancel] at g
      refine .cons j g ⟨slot Γ A b, ⟨_, _, _, z, by rw [← v], by rw [← l]; exact j⟩, ?_⟩
        (.done u n)
      have r := Head.root (From.start (valid (Subject.sound j))
        (A := sh A) (b := b.ren (under Nat.succ)) (a := var 0))
      rw [ContextStep.cancel] at r
      exact r
  | cons w t k _ i =>
    obtain ⟨_, g, q⟩ := k.wk w x
    exact .cons (applyLast x w) (.left (t.ren _) .var) ⟨_, g, .left q⟩ (i eq)

end FrontierResearch.DomainDescent
