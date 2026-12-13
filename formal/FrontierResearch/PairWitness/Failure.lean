import FrontierResearch.PairWitness.Finite

namespace FrontierResearch.PairWitness
open Tm Regular FiniteTable ContextInput ContextStep HeadCall
open Guard (changeSort)
universe u
variable {S : Type u} {P : Spec S} {e q r p : S}
  {Γ : List (Tm S)} {A B b a L : Tm S}

def beforeCall (A b a : Tm S) := app (app (var 0) a) (app (lam A b) a)
def afterCall (b a : Tm S) := app (app (var 0) a) (b.inst a)

/-- In addition to uniqueness of the answer candidate, the strict join
    is forced by one argument step. Even arbitrary result types are
    forbidden at every reduct of its body and of the inner contractum. -/
def Bad (P : Spec S) (e q r : S) :=
  ∃ Γ A b a,
    let t := tagged (var 0) b
    let I := beforeCall A b a
    let J := afterCall b a
    let V := box e I
    let U := hide e A t a
    let Δ := outer e r Γ V
    let Ξ := pair e r Γ V U
    R P Γ I (sort e) ∧ R P (A :: Γ) t (sort e) ∧ Erasing.One I J ∧
    R P Γ V (sort q) ∧ R P Γ U (sort e) ∧
    R P Δ (W e r V) (sort e) ∧ R P Δ (up U) (sort e) ∧
    R P Ξ call (up (tag r)) ∧
    (∀ C, R P Ξ call C → C = up (tag r)) ∧
    (∀ C s, R P Ξ call C → ¬ R P Ξ C (sort s)) ∧
    ¬ Red V U ∧ ¬ Red U V ∧ (∀ x, Red a x → ¬ R P Γ x A) ∧
    D P Γ J (sort e) ∧ ¬ Recover P Γ J ∧ ¬ Recover P Γ (b.inst a)

theorem isolate (g : Gate P e q r)
    (i : R P Γ (beforeCall A b a) (sort e))
    (t : R P (A :: Γ) (tagged (var 0) b) (sort e))
    (u : R P Γ (hide e A (tagged (var 0) b) a) (sort e))
    (bad : ¬ Recover P Γ (b.inst a)) : Bad P e q r := by
  have d : Erasing.One (beforeCall A b a) (afterCall b a) := .arg .beta
  have n : ¬ Recover P Γ (afterCall b a) := by
    rintro ⟨_, l, _, h⟩
    obtain ⟨_, _, rfl, _, z⟩ := ContextForce.rigid l
    obtain ⟨_, _, _, y, _⟩ := Pair.appInv h
    exact bad ⟨_, z, _, y⟩
  have s := (valid i).sorts g.base
  have v := Has.prod s (.wk i s) g.other
  have c := join e A (b := tagged (var 0) b) (a := a) d.red
  have no : ¬ Answer P (outer e r Γ (box e (beforeCall A b a)))
      (W e r (box e (beforeCall A b a))) (up (hide e A (tagged (var 0) b) a)) := by
    intro ans
    obtain ⟨_, l, y⟩ := (fork g v u d.red).mp ans
    exact n ⟨_, l, _, y⟩
  refine ⟨Γ, A, b, a, i, t, d, v, u, declaration g v, .wk u (forms g v),
    input g v u c, fun _ h => unique h, fun _ _ h y => no ⟨_, _, h, y⟩,
    ?_, ?_, ?_, Subject.reduction (Subject.sound i) d.red, n, bad⟩
  · intro h
    obtain ⟨_, _, eq, _⟩ := h.pi_inv
    cases eq
  · exact fun l => no ((exactTest g v u c).mpr ⟨_, l, v⟩)
  · exact fun _ l y => no (matched g v u d.red t l y)

private theorem carry (z : ContextInput.Rules P e)
    (k : R P Γ (var 0) (checker e A B))
    (d : R P (A :: Γ) b B) (w : R P Γ (pi A B) (sort p))
    (y : R P Γ a L) (l : Red A L)
    (bad : ¬ Recover P Γ (b.inst a)) :
    Bad (extend P e) (old e) last testSort := by
  obtain ⟨i, t, u, _⟩ := construction z k d w y l
  have m := embed e u
  rw [hideMap] at m
  apply isolate (b := changeSort old b) (a := changeSort old a) (A := changeSort old A)
    (gate z.ax (z.rule e)) (embed e i) (embed e t) m
  rw [← Guard.instanceEq]
  exact fun h => bad (projectRecover z.ax (z.rule e) h)

theorem build {T} (z : ContextInput.Rules P e) (d : R P Γ (app (lam A b) a) T)
    (bad : ¬ Recover P Γ (b.inst a)) :
    Bad (extend P e) (old e) last testSort := by
  obtain ⟨_, _, f, y, _⟩ := Pair.appInv d
  obtain ⟨B, _, r, x, w⟩ := Repair.generation f
  obtain ⟨_, _, eq, l, _⟩ := r.pi_inv
  cases eq
  have v := prepare z w
  have k : R P (checker e A B :: Γ) (var 0) (checker e (up A) (underOne B)) := .start v
  apply carry z k (Regular.below x v) (.wk w v) (.wk y v) (l.ren Nat.succ)
  rw [← ren_inst]
  exact fun h => bad (ContextForce.drop (valid w) h)

theorem failure (bad : ¬ EP P) :
    ∃ (n : Nat) (t : Table (Fin (n+1))) (j : Fin (n+1)), Component.Obstruction t.spec ∧
      Bad (extend (column t.spec j) j) (old j) last testSort := by
  apply Classical.byContradiction
  intro no
  apply bad
  suffices h : FiniteCalls from HeadCall.universal.mpr (fromCalls h) S P
  intro n t j ob Γ A b a T d
  apply Classical.byContradiction
  exact fun miss => no ⟨n, t, j, ob, build (rules t.spec j) d miss⟩

theorem refute (h : Bad P e q r) : ¬ EP P := by
  obtain ⟨_, _, _, _, _, _, _, _, _, w, u, t, _, miss, _⟩ := h
  intro ep
  obtain ⟨_, _, k, s⟩ := Pair.necessary ep w u t
  exact miss _ _ k s

end FrontierResearch.PairWitness
