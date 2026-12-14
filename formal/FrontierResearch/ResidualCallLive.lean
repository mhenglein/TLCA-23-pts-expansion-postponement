import FrontierResearch.ResidualCallRound

namespace FrontierResearch.ResidualCall
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {p s : S} {A B T U J : Tm S}
  {u a b d f h m n r x : Tm S} {i : Nat} {H : Source S}

theorem Site.rtyped (r : Site H m n) (x : R P Γ m T) : ∃ U, R P (H.ctx ++ Γ) H.term U := by
  induction r generalizing Γ T with
  | root => exact ⟨_, x⟩
  | fn _ i =>
    obtain ⟨_, _, f, _, _⟩ := Pair.appInv x
    exact i f
  | arg _ i =>
    obtain ⟨_, _, _, a, _⟩ := Pair.appInv x
    exact i a
  | ann _ i =>
    obtain ⟨_, _, _, _, p⟩ := Repair.generation x
    obtain ⟨_, d⟩ := domain p
    exact i d
  | body _ i =>
    obtain ⟨_, _, _, b, _⟩ := Repair.generation x
    simpa only [Source.over, Source.term, List.append_assoc, List.cons_append,
      List.nil_append] using i b
  | dom _ i =>
    obtain ⟨_, d⟩ := domain x
    exact i d
  | cod _ i =>
    obtain ⟨_, u⟩ := codomain x
    simpa only [Source.over, Source.term, List.append_assoc, List.cons_append,
      List.nil_append] using i u

def Hit (P : Spec S) (H : Source S) (Γ : List (Tm S)) (m n : Tm S) :=
  ∃ J, Site J m n ∧ From P H (J.ctx ++ Γ) J.ann J.body J.arg

theorem Hit.fn (r : Hit P H Γ m n) (a : Tm S) : Hit P H Γ (app m a) (app n a) := by
  obtain ⟨_, s, h⟩ := r
  exact ⟨_, .fn s, h⟩

theorem Hit.arg (r : Hit P H Γ m n) (f : Tm S) : Hit P H Γ (app f m) (app f n) := by
  obtain ⟨_, s, h⟩ := r
  exact ⟨_, .arg s, h⟩

theorem Hit.ann (r : Hit P H Γ m n) (b : Tm S) : Hit P H Γ (lam m b) (lam n b) := by
  obtain ⟨_, s, h⟩ := r
  exact ⟨_, .ann s, h⟩

theorem Hit.dom (r : Hit P H Γ m n) (B : Tm S) : Hit P H Γ (pi m B) (pi n B) := by
  obtain ⟨_, s, h⟩ := r
  exact ⟨_, .dom s, h⟩

theorem Hit.body (r : Hit P H (A :: Γ) m n) : Hit P H Γ (lam A m) (lam A n) := by
  obtain ⟨_, s, h⟩ := r
  refine ⟨_, .body s, ?_⟩
  simpa only [Source.over, List.append_assoc, List.cons_append, List.nil_append] using h

theorem Hit.cod (r : Hit P H (A :: Γ) m n) : Hit P H Γ (pi A m) (pi A n) := by
  obtain ⟨_, s, h⟩ := r
  refine ⟨_, .cod s, ?_⟩
  simpa only [Source.over, List.append_assoc, List.cons_append, List.nil_append] using h

end FrontierResearch.ResidualCall
