import HeadControl

/-! If Six holds and the fixed comparison fails, inspect the same
predicate, its call, and the exposed result throughout their reductions. -/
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

open PredicateBinder (base after testTy PairData both baseSort testSort)
open SingleChange (SomeSort)
open NeutralReflect (Generated Covered Tree)
open TwoActual (Six)
open ClosedReturn (Lost)
variable {I L p₀ : Tm S} {lo : Nat}

def Excluded (P : Spec S) (e : S) (m T : Tm S) :=
  ∀ ⦃v⦄, Red m v → (¬ Program P e [] v T) ∧ (¬ Closure P [] v T) ∧
    (¬ Surface v) ∧ BadLeaf v

theorem exclude (r : Rules P e) (test : ClosedSpecializes P e)
    (y : D P [] m T) (x : D P [] T (sort s))
    (h : ∀ ⦃v⦄, Red m v → ¬ Program P e [] v T) : Excluded P e m T := by
  have k : ∀ ⦃v⦄, Red m v → ¬ Closure P [] v T :=
    fun {_} q c => h q (c.program r test ⟨_, _, NeutralReflect.empty P⟩)
  have p : ¬ Surface m := by
    rintro ⟨_, v, n⟩
    exact k v (ofTree n (Subject.reduction y v) x)
  intro v u
  exact ⟨h u, k u, fun ⟨_, i, b⟩ => p ⟨_, u.trans i, b⟩, persistent p u⟩

theorem Program.axis (h : Program P e Γ m (sort s)) : ∃ t, P.ax s t := by
  obtain ⟨_, _, _, _, z, v, x, _, _, _, eq, _⟩ := h
  obtain ⟨_, u, l⟩ := eq.join
  have d := Subject.reduction (transport (Subject.sound x) (v.ordinary z)) u
  obtain ⟨_, _, rfl, p, _⟩ := l.pi_inv
  obtain ⟨_, w⟩ := domain d
  obtain ⟨_, _, rfl, q, _⟩ := p.pi_inv
  cases q.fromSort
  obtain ⟨_, y⟩ := domain w
  exact hasAxiom y

theorem excludeSort (r : Rules P e) (test : ClosedSpecializes P e)
    (d : D P [] m (sort s)) (k : ∀ ⦃w⦄, Red m w → ¬ Generated P [] w) :
    Excluded P e m (sort s) := by
  have c : Covered P [] := ⟨_, _, NeutralReflect.empty P⟩
  have p : ¬ Surface m := by
    rintro ⟨_, v, n⟩
    exact k v (treeGenerated r test c n (Subject.reduction d v))
  intro v u
  have h : ¬ Program P e [] v (sort s) := by
    intro g
    obtain ⟨_, x⟩ := g.axis
    exact k u (g.generate r test c x (Subject.reduction d u))
  exact ⟨h, fun y => h (y.program r test c), fun ⟨_, i, b⟩ => p ⟨_, u.trans i, b⟩, persistent p u⟩

theorem predicateExclusion (r : Rules P e) (six : Six P e lo) (v : PairData P e p₀ I L)
    (bad : Lost P [] L) :
    Excluded P e p₀ (testTy e) ∧
    Excluded P e (app p₀ (after e)) (sort e) ∧
    (∃ s, D P [] L (sort s)) ∧
    (∀ {s}, D P [] L (sort s) → Excluded P e L (sort s)) ∧
    (∀ ⦃w⦄, Red (app p₀ (after e)) w → ¬ Generated P [] w) ∧
    (∀ ⦃w⦄, Red L w → ¬ Generated P [] w) := by
  have test : ClosedSpecializes P e := (TwoActual.sixth r lo).mpr six
  have c : Covered P [] := ⟨_, _, NeutralReflect.empty P⟩
  have ax : D P [] (sort e) (sort e) := .ax r.ax
  have a := (both r).2
  have y := Subject.sound v.typed
  have d : D P [] (app p₀ (after e)) (sort e) := .app (B := sort e) y (Subject.sound a)
  have out := Subject.reduction d v.exposes.red
  obtain ⟨q, u⟩ := codomain out
  have t := instantiate u ax
  rw [inst_ren_succ] at t
  have no := TwoActual.noSort.mp bad
  have h : ∀ ⦃w⦄, Red (app p₀ (after e)) w → ¬ Generated P [] w :=
    fun {_} l g => no (atCall r six v (g.before l)).2
  have k : ∀ ⦃w⦄, Red L w → ¬ Generated P [] w :=
    fun {_} l g => no ((g.before l).sort r test c)
  have b : ∀ ⦃w⦄, Red (app p₀ (after e)) w → ¬ Program P e [] w (sort e) :=
    fun {_} l g => h l (g.generate r test c r.ax (Subject.reduction d l))
  refine ⟨exclude r test y (Subject.sound (testSort r)) ?_, exclude r test d ax b,
    ⟨q, t⟩, fun {_} l => excludeSort r test l k, h, k⟩
  · intro w l g
    have z := Subject.sound (baseSort r)
    have p := leaf r test c (PredicateBinder.normal e).2.1 (Subject.sound a) z
    have u := application r test c z (.wk ax z) (r.rule _) (Subject.reduction y l)
      (Subject.sound a) g p
    exact b (.app l .refl) u

end FrontierResearch.HeadDelivery
