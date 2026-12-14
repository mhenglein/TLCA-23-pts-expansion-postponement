import FrontierResearch.PredicateUseCount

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

theorem needed (n : NF m) (w : NonLam m) (d : Red (m.inst g) (lam A b)) :
    0 < count 0 m := by
  apply Nat.pos_of_ne_zero
  intro h
  rw [drop h] at d
  exact w.ren Nat.pred ((n.ren _).frozen d).symm

theorem headUse (e : S) (n : NF m) (w : NonLam m) (d : Red (m.inst g) (lam A b))
    (h : count 0 m ≤ 1) : m = var 0 ∨ Covered e 0 m := by
  induction m generalizing A b with
  | var i =>
    cases i with
    | zero => exact .inl rfl
    | succ i => exact .inr (.var (Nat.succ_ne_zero _))
  | sort => exact .inr .sort
  | pi =>
    obtain ⟨_, _, q, _, _⟩ := d.pi_inv
    cases q
  | lam => exact (w rfl).elim
  | app f a j _ =>
    cases n with
    | app n y u =>
      obtain ⟨_, _, t, _, k⟩ := Root.fromApp d
      rcases k with k | ⟨_, _, rfl, _⟩
      · cases k
      have l := needed n u t
      rw [count] at h
      have p : count 0 a = 0 := by omega
      right
      rcases j n u t (by omega) with rfl | v
      · exact .enter (independent e y p)
      · exact .app v (absent p e)

theorem outerApp (e : S) (n : NF (app f a)) (d : Red ((app f a).inst g) (pi A B))
    (h : count 0 (app f a) ≤ 1) : Covered e 0 (app f a) := by
  cases n with
  | app n y u =>
    obtain ⟨_, _, t, _, k⟩ := Root.fromApp d
    rcases k with k | ⟨_, _, rfl, _⟩
    · cases k
    have l := needed n u t
    rw [count] at h
    have p : count 0 a = 0 := by omega
    rcases headUse e n u t (by omega) with rfl | v
    · exact .enter (independent e y p)
    · exact .app v (absent p e)

theorem substitute (r : Rules P e) (v : PairData P e (lam A b) I L) (n : NF A) :
    R P [] (b.inst (after e)) (sort e) := by
  obtain ⟨_, _, h, d, _⟩ := Repair.generation v.typed
  obtain ⟨_, _, k, l, g⟩ := h.pi_inv
  change pi (base e) (sort e) = _ at k
  cases k
  cases n.frozen l
  exact instantiate (Has.reduce rfl d g) (PredicateBinder.both r).2

theorem atProduct (h : Head (pi X Y) m) : m = pi X Y := by
  cases h with
  | nil => rfl
  | cons s => cases s

theorem oneUse (r : Rules P e) (v : PairData P e p₀ I L) (n : NF p₀) (t : uses p₀ ≤ 1) :
    SomeSort P [] L := by
  obtain ⟨A, b, h, j⟩ := inspect v.exposes
  cases (n.frozen h.red).symm
  cases n with
  | lam x y =>
    have a := substitute r v x
    cases b with
    | var i =>
      cases i with
      | zero =>
        obtain ⟨_, _, u, _, _⟩ := Root.fromLam j.red
        cases u
      | succ i => exact covered r v .nil (.var (Nat.succ_ne_zero _))
    | sort => exact covered r v .nil .sort
    | lam =>
      obtain ⟨_, _, u, _, _⟩ := Root.fromLam j.red
      cases u
    | pi =>
      have q := atProduct j
      rw [inst, sub] at a
      exact SingleChange.stripDummy Tel.nil.valid ⟨_, _, .refl, q.symm ▸ a⟩
    | app => exact covered r v .nil (outerApp e y j.red t)

end FrontierResearch.PredicateUse
