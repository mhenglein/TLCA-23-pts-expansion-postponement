import FrontierResearch.PredicateBinderFinal

namespace FrontierResearch.PredicateUse
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh underOne)
open NormalTelescope (Rules Tel Supply prod feed dummy wrap closedRen closed anywhere check system)
open NormalReturn (arr arrRen)
open SingleChange (SomeSort)
open TwoActual (Input)
open ClosedReturn (H identity Lost)
open SingleChange (Change Trial tag packClosed arrow longer concat)
open HeadCall (CanType Recover)
open ActualIdentity (ident)
open TwinStream (Head)
open NormalTelescope (applyConv dummySort)
open MarkedStop (Hide)
open Delay (advance)
open FixedPredicate (Track still varStill variableAt openLam present)
open NormalTelescope (abs tail closeAbs closeProd)
open TwoActual (Six)
open PredicateBinder (PairData Failure before after base testTy delay predTy normal use applyTo)
open PrefixCalls (Walk)
open DelayedTree (Stable Fixed)
open NormalTelescope (scope)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p q s t o : S}
  {A B C L X Y T U V W I E F G M N f g b c a d m n z : Tm S}
  {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat} {i j k l lo : Nat}
  {R₀ D₀ p₀ r z₀ H₀ J K O y h u w : Tm S}

/-- A common reduct. Only the path from the left must preserve sorting. -/
def Link (k : Nat) (u w : Tm S) :=
  ∃ T, Walk k u T ∧ Red w T

theorem Link.same (m : Tm S) : Link k m m := ⟨m, .nil, .refl⟩

theorem Link.app (v : Link k A X) (w : Link k B Y) : Link k (app A B) (app X Y) := by
  obtain ⟨_, t, l⟩ := v
  obtain ⟨_, u, h⟩ := w
  exact ⟨_, t.app u, .app l h⟩

theorem Link.pi (v : Link k A X) (w : Link (k+1) B Y) : Link k (pi A B) (pi X Y) := by
  obtain ⟨_, t, l⟩ := v
  obtain ⟨_, u, h⟩ := w
  exact ⟨_, t.pi u, .pi l h⟩

theorem Link.lam (v : Link k A X) (w : Link (k+1) B Y) : Link k (lam A B) (lam X Y) := by
  obtain ⟨_, t, l⟩ := v
  obtain ⟨_, u, h⟩ := w
  exact ⟨_, t.lam u, .lam l h⟩

theorem Link.sorted (v : Link k m n) (l : Red m T) (d : R P Γ T (sort s)) :
    ∃ U, Red T U ∧ Red n U ∧ R P Γ U (sort s) := by
  obtain ⟨_, y, h⟩ := v
  obtain ⟨_, t, k⟩ := y.project l
  exact ⟨_, t.red, h.trans k, t.sorting d⟩

theorem rescue (r : Rules P e) (v : PairData P e p₀ I L)
    (u : Head (app p₀ (before e)) m) (w : Red (app p₀ (after e)) n) (j : Link k m n) :
    SomeSort P [] L := by
  obtain ⟨_, d⟩ := v.sorted
  obtain ⟨_, c, a, y⟩ := j.sorted (u.factor v.initial) (dummySort r d)
  obtain ⟨_, _, rfl, _, _⟩ := c.pi_inv
  exact SingleChange.stripDummy Tel.nil.valid ⟨_, _, v.exposes.factor (w.trans a), y⟩

theorem inspect (h : Head (app f a) (pi A B)) :
    ∃ X b, Head f (lam X b) ∧ Head (b.inst a) (pi A B) := by
  generalize k : app f a = t at h
  generalize l : pi A B = y at h
  induction h generalizing f with
  | nil => cases k; cases l
  | cons s h j =>
    cases l
    cases k
    cases s with
    | root => exact ⟨_, _, .nil, by assumption⟩
    | left p =>
      obtain ⟨_, _, g, d⟩ := j rfl rfl
      exact ⟨_, _, .cons p g, d⟩

theorem body (r : Rules P e) (v : PairData P e p₀ I L) (h : Head p₀ (lam X b))
    (g : Link 0 (b.inst (before e)) (b.inst (after e))) : SomeSort P [] L :=
  rescue r v ((h.left _).trans (.cons .root .nil)) ((h.left _).red.trans .beta) g

end FrontierResearch.PredicateUse
