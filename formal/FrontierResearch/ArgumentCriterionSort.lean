import FrontierResearch.ArgumentCriterionProbe

namespace FrontierResearch.ArgumentCriterion
open Tm Regular Repair PrefixCalls VariableArgument StationaryArgument
open PrefixCalls.Control (wide slim)
open VariableArgument.Control (tail smallTail)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e : S} {a : Tm S}

/-- Arbitrary variable maps include weakening past a fresh declaration.
    Typing in the new context is an explicit premise. -/
def Uniform (P : Spec S) (a : Tm S) :=
  ∀ (ρ : Nat → Nat) {Δ f A B}, Gets P Δ .tracked f (pi A B) →
    Infer P Δ (a.ren ρ) A → Gets P Δ .tracked (app f (a.ren ρ)) (B.inst (a.ren ρ))

def Test (P : Spec S) (Γ : List (Tm S)) (e : S) (a : Tm S) :=
  Gets P (slim e :: Γ) .tracked (app (var 0) (a.ren Nat.succ)) ((tail e).inst (a.ren Nat.succ))

def SequenceTest (P : Spec S) (Γ : List (Tm S)) (e : S) (a : Tm S) :=
  Assigned P (slim e :: Γ) (app (var 0) (a.ren Nat.succ)) ((tail e).inst (a.ren Nat.succ))

def UniformRun (P : Spec S) (a : Tm S) :=
  ∀ (ρ : Nat → Nat) {Δ f A B}, Assigned P Δ f (pi A B) →
    Infer P Δ (a.ren ρ) A → Assigned P Δ (app f (a.ren ρ)) (B.inst (a.ren ρ))

theorem Ready.uniform (r : Ready a) (P : Spec S) : Uniform P a :=
  fun ρ _ _ _ _ => Transfer.apply (r.ren ρ).transfer

theorem stopsIff (d : D P Γ a (sort e)) : Stops a ↔ Transfer a := by
  refine ⟨?_,Transfer.stops⟩
  rintro ⟨b,w,s⟩
  have h : Inert b := by
    refine ⟨fun r => s.normal r,?_⟩
    rintro _ _ rfl
    exact SortPaths.noLambda (Subject.reduction d w.red)
  apply Ready.transfer
  exact ⟨_,w,h⟩

/-- Only this one axiom and this one product rule are used. -/
theorem slimSort (v : Valid P .only Γ) (ax : P.ax e e) (ru : P.rule e e e) :
    R P Γ (slim e) (sort e) := by
  have z := v.sorts ax
  have x := Has.start z
  have y := Has.prod x ((valid x).extend x |>.sorts ax) ru
  have t := Has.wk x y
  have f := Has.wk (.start y) t
  have d := (valid f).sorts ax
  have k : R P (sort e :: var 1 :: pi (var 0) (sort e) :: sort e :: Γ) Probe.V (sort e) :=
    .app (B := sort e) (.wk f d) (.wk (.start t) d)
  exact .prod z (.prod y (.prod t (.prod d k ru) ru) ru) ru

/-- The test always has a reduction-only typing, even on failure. -/
theorem premises (ax : P.ax e e) (ru : P.rule e e e) (d : R P Γ a (sort e)) :
    Gets P (slim e :: Γ) .tracked (var 0) (wide e) ∧
    R P (slim e :: Γ) (a.ren Nat.succ) (sort e) ∧
    R P (slim e :: Γ) (app (var 0) (a.ren Nat.succ)) ((smallTail e).inst (a.ren Nat.succ)) := by
  have n := slimSort (valid d) ax ru
  have q : R P (slim e :: Γ) (var 0) (slim e) := .start n
  exact ⟨⟨_,(VariableArgument.strict e).1,q⟩,.wk d n,.app (B := smallTail e) q (.wk d n)⟩

theorem Test.sequence (h : Test P Γ e a) : SequenceTest P Γ e a := by
  obtain ⟨_,c,g⟩ := h
  exact ⟨_,.one c,g⟩

theorem SequenceTest.stops (h : SequenceTest P Γ e a) : Stops a := by
  obtain ⟨_,c,g⟩ := h
  obtain ⟨_,_,f,_,l⟩ := Pair.appInv g
  have b : BareResult.Bare (slim e) :=
    .prod .sort (.prod (.prod .var .sort) (.prod .var (.prod .sort (.app .var .var))))
  cases b.fixed (Pair.varInv f .zero)
  exact unshift (strip c l)

theorem Uniform.test (h : Uniform P a) (ax : P.ax e e) (ru : P.rule e e e)
    (d : R P Γ a (sort e)) : Test P Γ e a := by
  obtain ⟨g,t,_⟩ := premises ax ru d
  exact h Nat.succ (A := sort e) (B := tail e) g ⟨_,.refl,t⟩

theorem criterion (ax : P.ax e e) (ru : P.rule e e e) (d : R P Γ a (sort e)) :
    (Test P Γ e a ↔ Stops a) ∧ (Stops a ↔ Transfer a) ∧
    (Transfer a ↔ Ready a) ∧ (Ready a ↔ Uniform P a) := by
  have p := stopsIff (Subject.sound d)
  have q : Transfer a ↔ Ready a := by
    apply transferIff
    intro b r
    rintro _ _ rfl
    exact SortPaths.noLambda (Subject.reduction (Subject.sound d) r)
  exact ⟨⟨fun h => h.sequence.stops,fun h => (q.mp (p.mp h)).uniform P |>.test ax ru d⟩,
    p,q,⟨fun h => h.uniform P,fun h => q.mp (p.mp (h.test ax ru d).sequence.stops)⟩⟩

theorem sequenceIff (ax : P.ax e e) (ru : P.rule e e e) (d : R P Γ a (sort e)) :
    SequenceTest P Γ e a ↔ Test P Γ e a :=
  ⟨fun h => (criterion ax ru d).1.mpr h.stops,Test.sequence⟩

theorem uniformRunIff (ax : P.ax e e) (ru : P.rule e e e) (d : R P Γ a (sort e)) :
    UniformRun P a ↔ Uniform P a := by
  have ⟨_,p,q,k⟩ := criterion ax ru d
  constructor
  · intro h
    obtain ⟨⟨_,c,f⟩,t,_⟩ := premises ax ru d
    have test : SequenceTest P Γ e a :=
      h Nat.succ (A := sort e) (B := tail e) ⟨_,.one c,f⟩ ⟨_,.refl,t⟩
    exact k.mp (q.mp (p.mp test.stops))
  · intro h ρ _ _ _ _ g y
    exact g.apply y ((k.mpr h).ren ρ).transfer

end FrontierResearch.ArgumentCriterion
