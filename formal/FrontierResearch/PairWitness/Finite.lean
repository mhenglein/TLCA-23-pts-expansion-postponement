import FrontierResearch.PairWitness.Calls
import FrontierResearch.Component

namespace FrontierResearch.PairWitness
open Tm Regular FiniteTable Universal
open Guard (changeSort)
universe u
variable {S : Type u} {P : Spec S} {e q r : S}

/-- Complete just the old right column at e. The C041 filter is applied
    to the original finite table, before this operation or the two new sorts. -/
def column (P : Spec S) (e : S) : Spec S where
  ax s t := P.ax s t ∨ (s = e ∧ t = e)
  rule s t u := P.rule s t u ∨ (t = e ∧ u = e)

theorem rules (P : Spec S) (e : S) : ContextInput.Rules (column P e) e :=
  ⟨.inr ⟨rfl, rfl⟩, fun _ => .inr ⟨rfl, rfl⟩⟩

def FiniteTest :=
  ∀ (n : Nat) (t : Table (Fin (n+1))) (e : Fin (n+1)),
    Component.Obstruction t.spec → Test (extend (column t.spec e) e) (old e) last testSort

def FiniteCalls :=
  ∀ (n : Nat) (t : Table (Fin (n+1))) (e : Fin (n+1)),
    Component.Obstruction t.spec → HeadCall.Test (column t.spec e)

private theorem decodeCall {n} {t : Table (Fin (n+1))} {e : Fin (n+1)}
    {Γ : List (Tm Code)} {A b a T : Tm Code} {i : Code → Fin (n+1)} {g : Fin (n+1) → Code}
    (h : FiniteCalls)
    (d : R t.spec (Γ.map (changeSort i)) (changeSort i (app (lam A b) a)) (changeSort i T))
    (x : ∀ {s u}, t.spec.ax s u → Ω.ax (g s) (g u))
    (y : ∀ {s u v}, t.spec.rule s u v → Ω.rule (g s) (g u) (g v))
    (eq : (Γ.map (changeSort i)).map (changeSort g) = Γ)
    (eg : g e = none) (idb : changeSort g (changeSort i (b.inst a)) = b.inst a) :
    HeadCall.Recover Ω Γ (b.inst a) := by
  have ok : HeadCall.Recover (column t.spec e) (Γ.map (changeSort i))
      ((changeSort i b).inst (changeSort i a)) := by
    by_cases ob : Component.Obstruction t.spec
    · have lift : In t (column t.spec e) := ⟨fun a => .inl a, fun r => .inl r⟩
      exact h n t e ob (SignedRules.enlarge lift d)
    · obtain ⟨_, _, l, _, k⟩ := HeadCall.necessary (Component.postponement ob) d
      have lift : In t (column t.spec e) := ⟨fun a => .inl a, fun r => .inl r⟩
      exact ⟨_, l, _, SignedRules.enlarge lift k⟩
  obtain ⟨_, l, _, k⟩ := ok
  rw [← Guard.instanceEq] at l
  have z := Guard.reduces g l
  rw [idb] at z
  have ax : ∀ {s u}, (column t.spec e).ax s u → Ω.ax (g s) (g u) := by
    rintro s u (p | ⟨rfl, rfl⟩)
    · exact x p
    · rw [eg]; trivial
  have ru : ∀ {s u v}, (column t.spec e).rule s u v → Ω.rule (g s) (g u) (g v) := by
    rintro s u v (p | ⟨rfl, rfl⟩)
    · exact y p
    · rw [eg]; trivial
  have w := translate g ax ru k
  rw [eq] at w
  exact ⟨_, z, _, w⟩

/-- Track e and the contractum exactly. Only support for the original
    R proof is needed. The decoded R assignment need not be prescribed. -/
theorem fromCalls (h : FiniteCalls) : HeadCall.Test Ω := by
  intro Γ A b a T d
  obtain ⟨n, t, i, g, k, x, y, l, j⟩ :=
    number none d (app (sort none) (b.inst a))
  obtain ⟨eq, j'⟩ := Tm.app.inj j
  exact decodeCall (t := t) (T := T) (i := i) (g := g) h k x y l (Tm.sort.inj eq) j'

theorem finiteCalls (h : FiniteTest) : HeadCall.Test Ω :=
  fromCalls fun n t e ob => calls (rules t.spec e) (h n t e ob)

theorem criterion : (∀ (S : Type u) (P : Spec S), EP P) ↔ FiniteTest := by
  rw [HeadCall.universal]
  constructor
  · intro h n t e _ Γ A b a I v w i
    have z := rules t.spec e
    exact necessary (gate z.ax (z.rule _)) (HeadCall.universal.{0}.mpr h _ _) v w i
  · exact finiteCalls

end FrontierResearch.PairWitness
