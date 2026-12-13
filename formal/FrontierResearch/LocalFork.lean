import FrontierResearch.DomainTable

namespace FrontierResearch.LocalFork
open Tm Regular ContextInput PairWitness FamilyRoute DomainTable
open ContextStep (tagged underOne)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {e q r p t : S} {A B b a L : Tm S}

/-- The fork is applied to terms in P, without changing the sort set.
    The checker only uses the entries at the two formation inputs. -/
private theorem recover (g : Gate P e q r) (test : Test P e q r)
    (rule : P.rule p e e)
    (k : R P Γ (var 0) (checker e A B))
    (x : R P Γ A (sort p)) (d : R P (A :: Γ) b B)
    (w : R P Γ (pi A B) (sort t)) (y : R P Γ a L) (l : Red A L) :
    HeadCall.Recover P Γ (b.inst a) := by
  have h : R P Γ (app (var 0) a) (pi (B.inst a) (sort e)) :=
    .app (B := pi B (sort e)) (.reduce rfl k (.pi l .refl)) y
  have c : R P Γ (app (lam A b) a) (B.inst a) :=
    .app (.reduce rfl (.abs d w) (.pi l .refl)) y
  have z := (valid k).sorts g.base
  have v : R P Γ (box e (app (app (var 0) a) (app (lam A b) a))) (sort q) :=
    .prod z (.wk (.app (B := sort e) h c) z) g.other
  have j : R P (A :: Γ) (tagged (var 0) b) (sort e) :=
    .app (B := sort e) (fresh x k) d
  have s := (valid j).sorts g.base
  have f := Has.abs (.prod s (.wk j s) g.self) (.prod x s rule)
  have u : R P Γ (hide e A (tagged (var 0) b) a) (sort e) :=
    .app (B := sort e) (.reduce rfl f (.pi l .refl)) y
  have step : Erasing.One (app (app (var 0) a) (app (lam A b) a))
      ((tagged (var 0) b).inst a) := .arg .beta
  obtain ⟨_, path, sort⟩ := (fork g v u step.red).mp (test v u step)
  change Red (app (app (var 0) a) (b.inst a)) _ at path
  obtain ⟨_, _, rfl, _, tail⟩ := ContextForce.rigid path
  obtain ⟨_, _, _, answer, _⟩ := Pair.appInv sort
  exact ⟨_, tail, _, answer⟩

/-- Any rule used to form the original abstraction provides the column
    entry for its codomain. An inert domain needs no entry at all. -/
theorem calls (g : Gate P e q r) (col : Column P e)
    (right : ∀ {p i t}, P.rule p i t → P.rule i e e)
    (test : Test P e q r) : HeadCall.Test P := by
  intro Γ A b a T d
  obtain ⟨_, _, h, y, _⟩ := Pair.appInv d
  obtain ⟨B, _, path, u, w⟩ := Repair.generation h
  obtain ⟨_, _, eq, l, _⟩ := path.pi_inv
  cases eq
  obtain ⟨p, _, x, bsort, rule⟩ := Pair.form w
  by_cases stop : Inert P p
  · have eq := (bare (Subject.sound x) stop).fixed l
    cases eq
    exact ⟨_, .refl, _, instantiate u y⟩
  have s := (valid bsort).sorts g.base
  have v : R P Γ (checker e A B) (sort e) :=
    .prod x (.prod bsort (.wk s bsort) (right rule)) (col.rule stop)
  have k : R P (checker e A B :: Γ) (var 0) (checker e (up A) (underOne B)) := .start v
  have a' := recover g test (col.rule stop) k (.wk x v) (below u v)
    (.wk w v) (.wk y v) (l.ren Nat.succ)
  unfold up at a'
  rw [← ren_inst] at a'
  exact ContextForce.drop (valid w) a'

theorem criterion (g : Gate P e q r) (col : Column P e)
    (right : ∀ {p i t}, P.rule p i t → P.rule i e e) :
    EP P ↔ Test P e q r :=
  ⟨necessary g, fun test => (DomainTable.call col).mpr (calls g col right test)⟩

/-- The extra sort r has no column entry, but cannot be a second input. -/
theorem extended (P : Spec S) (e : S) :
    let Q := extend (column P e) e
    EP Q ↔ Test Q (old e) last testSort := by
  apply criterion (gate (rules P e).ax ((rules P e).rule e)) (DomainTable.extended P e)
  rintro p (_ | (_ | i)) t h
  · rcases p with _ | (_ | p) <;> rcases t with _ | (_ | t) <;> cases h
  · exact ⟨rfl,rfl⟩
  · exact .inr ⟨rfl,rfl⟩

/-- Even the full Gate hypotheses forbid using the old full-column lemma. -/
theorem missing (g : Gate P e q r) : ¬ P.rule r e e := by
  intro h
  have d := g.force h
  subst q
  exact g.terminal g.base

/-- A real fork in a prefix containing r. Neither input quantifier in the
    pointwise test is limited to a translation of an old judgment. -/
theorem freshInput (g : Gate P e q r) :
    let E := sort e
    let I := app (lam E E) E
    let Γ := [sort r]
    R P Γ (box e I) (sort q) ∧ R P Γ (hide e E E E) (sort e) ∧
      Erasing.One I (E.inst E) ∧
      Answer P (outer e r Γ (box e I)) (W e r (box e I)) (up (hide e E E E)) := by
  let E := sort e
  let I := app (lam E E) E
  let Γ := [sort r]
  have d : R P Γ E E := .wk (.ax g.base) (.ax g.start)
  have l := Has.wk d d
  have f := Has.prod d l g.self
  have a : R P Γ I E := .app (B := E) (.abs l f) d
  have v : R P Γ (box e I) (sort q) := .prod d (.wk a d) g.other
  have u : R P Γ (hide e E E E) E :=
    .app (B := E) (.abs (.prod l (.wk l l) g.self) f) d
  have one : Erasing.One I (E.inst E) := .beta
  exact ⟨v, u, one, (fork g v u one.red).mpr ⟨_, .refl, d⟩⟩

end FrontierResearch.LocalFork
