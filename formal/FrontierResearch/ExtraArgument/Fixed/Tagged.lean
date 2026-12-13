import FrontierResearch.ExtraArgument.Fixed.Three

/-! Replace just the inner r with a sort from one finite table.
    The subject being tested is still the original λd:r.x. -/
namespace FrontierResearch.ExtraArgument.Fixed
open Tm Regular Uniqueness
open PairWitness (up box K tag outer nodes)
open HeadCall (CanType)
open TwinStream (Head)
open FiniteTable (Table)

def code (t : Table Nat) (i : Nat) : S := PairWitness.old (Universal.tag t i)
def Tagged (s : S) := ∃ t i, s = code t i
def inner (s : S) : T := box e (tag s)
def call (s : S) (Z : T) := app (up (lam Z (inner s))) (var 0)

theorem innerSize (s : S) : nodes (inner s) = 7 := rfl
theorem innerNormal (s : S) : NF (inner s) :=
  .pi .sort (.app .var (.lam .sort .var) (by intro _ _ x; cases x))

theorem callStep (s : S) (Z : T) : WeakHead.Step (call s Z) (inner s) := by
  have t := WeakHead.Step.root (A := up Z) (b := ContextStep.underOne (inner s)) (a := var 0)
  rw [ContextStep.cancel] at t
  exact t

variable {Γ : List T} {U V Z X : T} {s p t j i : S}

theorem callOrdinary (u : R Θ Γ (call s Z) E) : Ordinary Γ (call s Z) :=
  fromProduct u (callStep s Z).red (qBox (Subject.reduction (Subject.sound u) (callStep s Z).red))

theorem callExact (u : R Θ Γ (call s Z) E) :
    Answer Γ (call s Z) ↔ CanType Θ Γ (inner s) := by
  rw [criterion u (callOrdinary u)]
  constructor
  · rintro ⟨_,_,l,t⟩
    rwa [(innerNormal s).frozen ((Head.cons (callStep s Z) .nil).factor l)] at t
  · exact fun t => ⟨_,_,(callStep s Z).red,t⟩

def SharpTest := ∀ {Γ s Z}, Tagged s → Prior Γ → R Θ Γ (call s Z) E → Answer Γ (call s Z)

theorem taggedWorks (a : Tagged p) (u : R Θ Γ U (sort p)) : Works Γ U := by
  intro d
  obtain ⟨_,_,rfl⟩ := a
  obtain ⟨_,c,h⟩ := (wants u).mpr d
  rcases related (Subject.sound u) h c (.inr rfl) with b|b <;> cases b

private theorem rule (a : Tagged p) : Θ.rule p e e := by
  obtain ⟨_,_,rfl⟩ := a
  trivial

private theorem remove {A : T} (v : Valid Θ .only Γ)
    (d : ∃ X, Red (up U) X ∧ R Θ (A :: Γ) X (sort p)) :
    ∃ X, Red U X ∧ R Θ Γ X (sort p) := by
  obtain ⟨_,l,k⟩ := d
  have t := l.ren Nat.pred
  unfold up at t
  rw [Thin.lower] at t
  exact ⟨_,t,Thin.drop v k l⟩

/-- Recover the inner lambda after dropping w, d, x, k from the
    relevant sort derivation. No axiom or product functionality needed. -/
private theorem recoverInner (u : R Θ Γ U (sort i)) (k : R Θ Γ (K e s V) E)
    (h : CanType Θ (up U :: outer e s Γ V) (inner s)) :
    CanType Θ (U :: Γ) (Early.lastArg s) := by
  obtain ⟨_,z⟩ := h
  obtain ⟨_,w⟩ := codomain z
  have a := Has.wk u k
  have l := (valid a).extend a
  have y := Thin.drop l w (Red.refl (t := up (tag s)))
  change R Θ _ (((tag s).ren Nat.succ).ren Nat.pred) _ at y
  rw [Thin.lower] at y
  obtain ⟨_,_,_,f,_⟩ := Pair.appInv y
  obtain ⟨_,_,_,b,g⟩ := Repair.generation f
  obtain ⟨_,_,j,x,r'⟩ := Pair.form g
  cases view (Subject.sound j) with
  | ax ax c =>
    cases sortEq c
    obtain ⟨_,d,t⟩ := remove (A := K e s V) (valid u) (remove (A := up U) (valid a)
      (remove (A := sort s) l ⟨_,Pair.varInv b (.succ .zero),x⟩))
    have m := ((valid u).extend u).sorts ax
    have n := Has.reduce rfl (Has.start u) (d.ren Nat.succ)
    exact ⟨_, .abs (.wk n m) (.prod m (.wk (.wk t u) m) r')⟩

/-- k and the enclosing product return external e. The argument to k
    still uses the internal axiom and product rule. -/
theorem packTagged (g : Prior Γ) (y : Tagged i)
    (o : Tagged p) (l : Tagged j) (ax : Θ.ax s t) (z : Θ.rule t p j)
    (v : R Θ Γ V (sort p)) (u : R Θ Γ U (sort i)) (c : Conv V U) :
    R Θ Γ (K e s V) E ∧ Prior (up U :: outer e s Γ V) ∧
      R Θ (up U :: outer e s Γ V) (call s (up V)) E := by
  have b := (valid v).sorts ax
  have m := Has.prod b (.wk v b) z
  have k : R Θ Γ (K e s V) E := .prod m (.wk ((valid v).sorts gate.base) m) (rule l)
  have a := Has.wk v k
  have d := (valid (Has.start a)).sorts ax
  have n := Has.abs (.wk (Has.start a) d) (.prod d (.wk (.wk a a) d) z)
  have f := Has.wk (.start k) a
  change R Θ _ _ (up (up (K e s V))) at f
  simp only [up, K, ren, ren_ren] at f
  unfold up at n
  simp only [ren_ren] at n
  have h := Has.app (B := E) f n
  have r' := (valid h).sorts gate.base
  have b' : R Θ _ (inner s) E := .prod r' (.wk h r') gate.self
  have fn := Has.abs b' (.prod a r' (rule o))
  have x := Has.wk u k
  obtain ⟨_,p',q'⟩ := (Spines.convRen c Nat.succ).join
  have r0 : R Θ (up U :: outer e s Γ V) (call s (up V)) E :=
    .app (B := E) (.reduce rfl (.wk fn x) (.pi (p'.ren Nat.succ) .refl))
      (.reduce rfl (.start x) (q'.ren Nat.succ))
  have v' := (g.more k (direct k)).more x (taggedWorks y x)
  exact ⟨k,v',r0⟩

theorem fromTagged (test : SharpTest) (g : Prior Γ) (w : Tagged s) (y : Tagged i)
    (o : Tagged p) (l : Tagged j) (ax : Θ.ax s t) (z : Θ.rule t p j)
    (v : R Θ Γ V (sort p)) (u : R Θ Γ U (sort i)) (c : Conv V U) :
    CanType Θ (U :: Γ) (Early.lastArg s) := by
  obtain ⟨k,v',r0⟩ := packTagged g y o l ax z v u c
  exact recoverInner u k ((callExact r0).mp (test w v' r0))

end FrontierResearch.ExtraArgument.Fixed
