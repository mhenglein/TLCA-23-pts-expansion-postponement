import FrontierResearch.ResidualCallLive

namespace FrontierResearch.ResidualCall
open Tm Regular
open SingleChange (SomeSort)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z : List (Tm S)} {p s t : S} {A B L X Y T J : Tm S}
  {u v a b c d f g h m n r w x y z : Tm S} {i j k l : Nat} {H : Source S}

/-- Contract in the body before the annotation so that the local
    substitution attached to each contraction still has its old target. -/
theorem Mark.split (r : Mark P H Γ m n) {Q : Tm S → Prop} (h : Q m) (k : ¬ Q n) :
    ∃ u v, Red m u ∧ Hit P H Γ u v ∧ Red v n ∧ Q u ∧ ¬ Q v := by
  induction r generalizing Q with
  | var | sort => exact (k h).elim
  | @app _ f g a c l t i j =>
    by_cases y : Q (Tm.app g a)
    · obtain ⟨_, _, u, d, v, w⟩ := j (Q := fun z => Q (Tm.app g z)) y k
      exact ⟨_, _, .app l.red u, d.arg _, .app .refl v, w⟩
    · obtain ⟨_, _, u, d, v, w⟩ := i (Q := fun z => Q (Tm.app z a)) h y
      exact ⟨_, _, .app u .refl, d.fn _, .app v t.red, w⟩
  | @lam _ A X b d l t i j =>
    by_cases y : Q (Tm.lam A d)
    · obtain ⟨_, _, u, z, v, w⟩ := i (Q := fun z => Q (Tm.lam z d)) y k
      exact ⟨_, _, .lam u t.red, z.ann _, .lam v .refl, w⟩
    · obtain ⟨_, _, u, z, v, w⟩ := j (Q := fun z => Q (Tm.lam A z)) h y
      exact ⟨_, _, .lam .refl u, z.body, .lam l.red v, w⟩
  | @pi _ A X B Y l t i j =>
    by_cases y : Q (Tm.pi A Y)
    · obtain ⟨_, _, u, z, v, w⟩ := i (Q := fun z => Q (Tm.pi z Y)) y k
      exact ⟨_, _, .pi u t.red, z.dom _, .pi v .refl, w⟩
    · obtain ⟨_, _, u, z, v, w⟩ := j (Q := fun z => Q (Tm.pi A z)) h y
      exact ⟨_, _, .pi .refl u, z.cod, .pi l.red v, w⟩
  | @beta _ A b d a c g l t i j =>
    by_cases y : Q (Tm.app (Tm.lam A d) a)
    · by_cases s : Q (Tm.app (Tm.lam A d) c)
      · exact ⟨_, _, .app (.lam .refl l.red) t.red,
          ⟨_, .root, g.red .refl l.red t.red⟩, .refl, s, k⟩
      · obtain ⟨_, _, u, z, v, w⟩ := j (Q := fun z => Q (Tm.app (Tm.lam A d) z)) y s
        exact ⟨_, _, .app (.lam .refl l.red) u, z.arg _, (Red.app .refl v).trans .beta, w⟩
    · obtain ⟨_, _, u, z, v, w⟩ := i (Q := fun z => Q (Tm.app (Tm.lam A z) a)) h y
      exact ⟨_, _, .app (.lam .refl u) .refl, z.body.fn _,
        (Red.app (.lam .refl v) t.red).trans .beta, w⟩

def Actual (P : Spec S) (H : Source S) (Γ : List (Tm S)) (x n : Tm S) (s : S) :=
  ∃ u v J, Red x u ∧ Site J u v ∧ From P H (J.ctx ++ Γ) J.ann J.body J.arg ∧
    R P Γ u (sort s) ∧ ¬ R P Γ v (sort s) ∧ (∃ T, R P (J.ctx ++ Γ) J.term T) ∧
    Failure P (J.over Γ) ∧ ∃ w, Red v w ∧ Red n w

theorem lost (r : Mark P H Γ m n) (l : Red m x) (y : R P Γ x (sort s))
    (z : ¬ SomeSort P Γ n) (d : D P Γ m T) : Actual P H Γ x n s := by
  obtain ⟨_, j, g⟩ := r.project l d
  obtain ⟨_, _, t, ⟨_, h, u⟩, a, v, k⟩ := j.split (Q := fun f => R P Γ f (sort s)) y
    (fun p => z ⟨_, _, g, p⟩)
  exact ⟨_, _, _, t, h, u, v, k, h.rtyped v,
    fail fun w => k (keepSort w v (h.mark (Subject.sound v))), _, a, g⟩

theorem From.follow (h : From P H (Z ++ Γ) A b a)
    (j : From P ⟨Z ++ Γ,A,b,a⟩ Δ L g w) : From P H Δ L g w := by
  obtain ⟨_, v, x, y, z⟩ := j
  exact (h.move v).red x y z

theorem From.bad {J : Source S} (h : From P H (J.ctx ++ Γ) J.ann J.body J.arg)
    (k : Failure P (J.over Γ)) : Failure P H := by
  obtain ⟨_, _, _, _, _, _, _, _, u, v⟩ := k
  exact ⟨_, _, _, _, _, _, _, _, h.follow u, v⟩

end FrontierResearch.ResidualCall
