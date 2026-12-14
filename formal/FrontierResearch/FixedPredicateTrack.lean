import FrontierResearch.FixedPredicateFrame

namespace FrontierResearch.FixedPredicate
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalReturn (arr)
open ActualIdentity (ident)
open TwinStream (Head)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {p q t : S}
  {A B X T U f b c a d m n : Tm S} {i j k l : Nat}

/-- Every R assignment of every reduct descends from T.
    Does not assert existence, even at the source. -/
def Track (P : Spec S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∀ {n U}, Red m n → R P Γ n U → Red T U

theorem variableAt (l : Lookup Γ i T) : Track P Γ (var i) T := by
  intro n U k d
  cases NF.var.frozen k
  exact Pair.varInv d l

theorem trackId (A : Tm S) : Track P Γ (ident A) (arr A A) := by
  intro n U k d
  obtain ⟨_, _, rfl, l, h⟩ := Root.fromLam k
  cases NF.var.frozen h
  obtain ⟨_, _, f, y, _⟩ := Repair.generation d
  exact (Red.pi l ((l.ren _).trans (Pair.varInv y .zero))).trans f

theorem abstraction (v : ∀ {X}, Red A X → Track P (X :: Γ) b B) :
    Track P Γ (lam A b) (pi A B) := by
  intro n U k d
  obtain ⟨_, _, rfl, l, h⟩ := Root.fromLam k
  obtain ⟨_, _, f, y, _⟩ := Repair.generation d
  exact (Red.pi l (v l h y)).trans f

theorem factor (h : Head m n) (p : Red m (lam A B)) : Red n (lam A B) := by
  induction h with
  | nil => exact p
  | cons k _ i =>
    rcases WeakHead.project k p with r | ⟨_, t, _⟩
    · exact i r
    · cases t

theorem Track.step (v : Track P Γ f T) (j : Head T (pi A B))
    (l : ∀ {X b}, Red f (lam X b) → Track P Γ (b.inst a) (B.inst a)) :
    Track P Γ (app f a) (B.inst a) := by
  intro n U k d
  obtain ⟨_, _, p, q, u⟩ := Root.fromApp k
  rcases u with rfl | ⟨_, _, rfl, t⟩
  · obtain ⟨_, _, x, _, r⟩ := Pair.appInv d
    obtain ⟨_, _, eq, _, w⟩ := (j.factor (v p x)).pi_inv
    cases eq
    exact ((Root.arg B q).trans (w.sub _)).trans r
  · exact l p ((Root.arg _ q).trans t) d

theorem Track.call (v : Track P Γ f (pi A B)) (p : Head f (lam X b))
    (u : Track P Γ (b.inst a) (B.inst a)) : Track P Γ (app f a) (B.inst a) := by
  apply v.step .nil
  intro D c r n U k d
  obtain ⟨_, _, eq, _, l⟩ := Root.fromLam (factor p r)
  cases eq
  exact u ((l.sub (single a)).trans k) d

theorem Track.neutral (v : Track P Γ f T) (j : Head T (pi A B))
    (p : ∀ {X b}, ¬ Red f (lam X b)) (a : Tm S) : Track P Γ (app f a) (B.inst a) :=
  v.step j (fun r => (p r).elim)

end FrontierResearch.FixedPredicate
