import FrontierResearch.ExtraArgument.Fixed.Exposure

/-! A seven-node, normal product reached by a single head step. -/
namespace FrontierResearch.ExtraArgument.Fixed
open Tm Regular Uniqueness
open PairWitness (up box tag nodes)
open HeadCall (CanType)
open TwinStream (Head)

universe v
variable {Γ : List T} {U V X Y : T}

def seven : T := box e (tag r)
def start (Z : T) := app (up (lam Z seven)) (var 0)

theorem size : nodes seven = 7 := rfl

theorem normal (l : Red seven X) : X = seven := by
  apply l.preserve (Q := fun t => t = seven) _ rfl
  rintro _ _ rfl p
  cases p with
  | pi a b =>
    cases a
    cases b with
    | app c d =>
      cases c
      cases d with | lam u v => cases u; cases v; rfl

theorem step (Z : T) : WeakHead.Step (start Z) seven := by
  have t := WeakHead.Step.root (A := up Z) (b := ContextStep.underOne seven) (a := var 0)
  rw [ContextStep.cancel] at t
  exact t

theorem unique (red : Red (start V) (pi X Y)) : pi X Y = seven :=
  normal ((Head.cons (step V) .nil).factor red)

theorem qBox {B : T} (h : D Θ Γ (pi E B) E) : D Θ Γ (pi E B) (sort q) := by
  cases view h with
  | prod x y w c =>
    cases sortEq c
    cases view x with
    | ax a k =>
      cases sortEq k
      have only : ∀ {s}, Θ.ax e s → s = e := by
        rintro (_|(_|(_|_))) t <;> first | rfl | cases t
      cases only a
      cases rightE (.inl rfl) (.inl rfl) w
      exact .prod x y gate.other

theorem ordinaryStart (u : R Θ Γ (start V) E) : Ordinary Γ (start V) :=
  fromProduct u (step V).red (qBox (Subject.reduction (Subject.sound u) (step V).red))

theorem exactStart (u : R Θ Γ (start V) E) :
    Answer Γ (start V) ↔ CanType Θ Γ seven := by
  rw [criterion u (ordinaryStart u)]
  constructor
  · rintro ⟨_,_,l,t⟩
    rwa [unique l] at t
  · exact fun t => ⟨_,_,(step V).red,t⟩

abbrev ambient (Γ : List T) (V U : T) := up U :: PairWitness.outer e r Γ V

private theorem atTag (v : R Θ Γ V (sort q)) :
    R Θ (ambient Γ V V) (tag r) E := by
  have k := PairWitness.forms gate v
  have a := Has.wk v k
  have s := (valid (Has.start a)).sorts gate.start
  have t := Has.abs (.wk (Has.start a) s) (.prod s (.wk (.wk a a) s) gate.left)
  have f := Has.wk (.start k) a
  change R Θ _ _ (up (up (PairWitness.K e r V))) at f
  simp only [up, PairWitness.K, ren, ren_ren] at f
  unfold up at t
  simp only [ren_ren] at t
  exact .app (B := E) f t

/-- With k:(r → V) → e and x:U form (λz:V.Πw:e.k (λd:r.z)) x.
    V is in the original context and is shifted past k. -/
theorem startTyped (v : R Θ Γ V (sort q)) (u : R Θ Γ U E) (c : Conv V U) :
    R Θ (ambient Γ V U) (start (up V)) E := by
  have k := PairWitness.forms gate v
  have t := atTag v
  have a := Has.wk v k
  have s := (valid t).sorts gate.base
  have b : R Θ (ambient Γ V V) seven E := .prod s (.wk t s) gate.self
  have f := Has.abs b (.prod a s gate.right)
  have j := Has.wk u k
  obtain ⟨_, l, h⟩ := (Spines.convRen c Nat.succ).join
  exact .app (B := E) (.reduce rfl (.wk f j) (.pi (l.ren Nat.succ) .refl))
    (.reduce rfl (.start j) (h.ren Nat.succ))

theorem recover (v : R Θ Γ V (sort q)) (u : R Θ Γ U E)
    (t : CanType Θ (ambient Γ V U) seven) : Answer Γ U := by
  obtain ⟨_, h⟩ := t
  obtain ⟨_, b⟩ := codomain h
  have k := PairWitness.forms gate v
  have w := Has.wk u k
  have y := Thin.drop ((valid w).extend w) b (Red.refl (t := up (tag r)))
  change R Θ _ (((tag r).ren Nat.succ).ren Nat.pred) _ at y
  rw [Thin.lower] at y
  exact (Early.demand gate u).mpr (PairWitness.extract gate v u y)

def SevenTest := ∀ {Γ Z}, R Θ Γ (start Z) E → Answer Γ (start Z)

theorem sufficient (test : SevenTest) : PairWitness.Test Θ e q r := by
  intro Γ A b a I v u j
  have c := PairWitness.join e A j.red
  have t := startTyped v u c
  have h := recover v u ((exactStart t).mp (test t))
  exact (PairWitness.exactTest gate v u c).mpr ((Early.demand gate u).mp h)

theorem sevenCriterion : (∀ (S : Type v) (P : Spec S), EP P) ↔ SevenTest := by
  constructor
  · intro ep Γ Z u
    obtain ⟨_, d⟩ := ordinaryStart u
    exact Early.termCriterion.mp ep ((valid u).extend u) d
  · exact fun t => PairWitness.fixed.mpr (sufficient t)

end FrontierResearch.ExtraArgument.Fixed
