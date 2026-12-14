import FrontierResearch.Uniqueness

namespace FrontierResearch.FinitePlan
open Tm Regular
universe u

/-- A request to sort one particular codomain in its actual context. -/
structure Node (S : Type u) where
  ctx : List (Tm S)
  term : Tm S
  level : S

/-- Exactly one entry per lambda in the subject. No entry is made for a lambda
    in a side proof or in the type to which we reduce. -/
inductive Plan (P : Spec S) :
    List (Tm S) → Tm S → Tm S → List (Node S) → Prop
  | ax {Γ s t} : P.ax s t → Plan P Γ (sort s) (sort t) []
  | get {Γ i A} : Lookup Γ i A → Plan P Γ (var i) A []
  | prod {Γ A B p q t L K} : Plan P Γ A (sort p) L →
      Plan P (A :: Γ) B (sort q) K → P.rule p q t →
      Plan P Γ (pi A B) (sort t) (L ++ K)
  | abs {Γ A b B p q t L K} : Plan P Γ A (sort p) L →
      Plan P (A :: Γ) b B K → D P (A :: Γ) B (sort q) → P.rule p q t →
      Plan P Γ (lam A b) (pi A B) (⟨A :: Γ, B, q⟩ :: (L ++ K))
  | app {Γ f a A B L K} : Plan P Γ f (pi A B) L → Plan P Γ a A K →
      Plan P Γ (app f a) (B.inst a) (L ++ K)
  | reduce {Γ m T U L} : Plan P Γ m T L → Red T U → Plan P Γ m U L

variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m A B T U : Tm S} {s : S}
variable {L K : List (Node S)} {X : Node S → Prop} {x : Node S}

def lambdas : Tm S → Nat
  | .lam A b => (lambdas A + lambdas b) + 1
  | .pi A B | .app A B => lambdas A + lambdas B
  | _ => 0

theorem count (p : Plan P Γ m T L) : L.length = lambdas m := by
  induction p <;> simp only [List.length_nil, List.length_cons, List.length_append, lambdas, *]

theorem deeper (p : Plan P Γ m T L) (k : x ∈ L) : Γ.length < x.ctx.length := by
  induction p with
  | ax | get => cases k
  | app _ _ i j => exact (List.mem_append.mp k).elim i j
  | prod _ _ _ i j =>
    rcases List.mem_append.mp k with h | h
    · exact i h
    · exact Nat.lt_trans (Nat.lt_succ_self _) (j h)
  | abs _ _ _ _ i j =>
    rcases List.mem_cons.mp k with rfl | h
    · exact Nat.lt_succ_self _
    rcases List.mem_append.mp h with g | g
    · exact i g
    · exact Nat.lt_trans (Nat.lt_succ_self _) (j g)
  | reduce _ _ i => exact i k

theorem ordinary (p : Plan P Γ m T L) (v : Valid P .ordinary Γ) : D P Γ m T := by
  induction p with
  | ax a => exact v.sorts a
  | get l => exact v.vars l
  | prod _ _ r i j => exact .prod (i v) (j (v.extend (i v))) r
  | abs _ _ d r i j => exact .abs (j (v.extend (i v))) (.prod (i v) d r)
  | app _ _ i j => exact .app (i v) (j v)
  | reduce _ r i =>
    rcases regular (i v) with ⟨_, rfl⟩ | ⟨_, d⟩
    · rw [r.fromSort]; exact i v
    · exact .conv rfl (i v) (Subject.reduction d r) (.red r)

/-- An inhabited instance of the second formation premise. -/
def Request (P : Spec S) (x : Node S) :=
  D P x.ctx x.term (sort x.level) ∧
  ∃ Δ A p t b, x.ctx = A :: Δ ∧ D P Δ A (sort p) ∧ P.rule p x.level t ∧ D P x.ctx b x.term

theorem requested (p : Plan P Γ m T L) (v : Valid P .ordinary Γ) (k : x ∈ L) :
    Request P x := by
  induction p with
  | ax | get => cases k
  | app _ _ i j => exact (List.mem_append.mp k).elim (i v) (j v)
  | prod a _ _ i j => exact (List.mem_append.mp k).elim (i v) (j (v.extend (ordinary a v)))
  | abs a b d r i j =>
    have w := v.extend (ordinary a v)
    rcases List.mem_cons.mp k with rfl | h
    · exact ⟨d, _, _, _, _, _, rfl, ordinary a v, r, ordinary b w⟩
    exact (List.mem_append.mp h).elim (i v) (j w)
  | reduce _ _ i => exact i v k

/-- A family must meet every request list at every one of its members. -/
def Meets (P : Spec S) (X : Node S → Prop) :=
  ∀ ⦃x⦄, X x → ∀ ⦃L⦄, Plan P x.ctx x.term (sort x.level) L → ∃ y ∈ L, X y

def Trap (P : Spec S) (X : Node S → Prop) :=
  (∃ x, X x) ∧ (∀ ⦃x⦄, X x → Request P x) ∧ Meets P X

def Cone (X : Node S → Prop) (x : Node S) :=
  ∀ ⦃V⦄, Red x.term V → X ⟨x.ctx, V, x.level⟩

end FrontierResearch.FinitePlan
