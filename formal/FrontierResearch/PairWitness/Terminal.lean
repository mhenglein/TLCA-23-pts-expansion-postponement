import FrontierResearch.PairWitness.Principal
import FrontierResearch.ContextForce

namespace FrontierResearch.PairWitness
open Tm Regular TwinStream
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {U V T : Tm S} {e q r : S}

/-- The three special sorts have different roles. The result of forming
    the product at r need not be unique. -/
structure Gate (P : Spec S) (e q r : S) : Prop where
  base : P.ax e e
  start : P.ax r r
  only : ∀ {t}, P.ax r t → t = r
  force : ∀ {t u}, P.rule r t u → t = q
  terminal : ∀ {t}, ¬ P.ax q t
  left : P.rule r q e
  right : P.rule q e e
  self : P.rule e e e
  other : P.rule e e q
  cod : ∀ {s t}, P.rule s t q → t = e

def K (e r : S) (V : Tm S) := pi (pi (sort r) (up V)) (sort e)

/-- In k:K,y:V this is k (λd:r.y). -/
def tag (r : S) : Tm S := app (var 1) (lam (sort r) (var 1))

/-- In Γ,k:K apply the displayed function to k. -/
def W (e r : S) (V : Tm S) :=
  app (up (lam (K e r V) (pi (up V) (tag r)))) (var 0)

abbrev outer (e r : S) (Γ : List (Tm S)) (V : Tm S) := K e r V :: Γ
abbrev pair (e r : S) (Γ : List (Tm S)) (V U : Tm S) :=
  ctx (outer e r Γ V) (W e r V) (up U)

theorem step (e r : S) (V : Tm S) : WeakHead.Step (W e r V) (pi (up V) (tag r)) := by
  have p := WeakHead.Step.root (A := up (K e r V))
    (b := ContextStep.underOne (pi (up V) (tag r))) (a := var 0)
  rw [ContextStep.cancel] at p
  exact p

theorem normal {X : Tm S} (h : Red (tag r) X) : X = tag r := by
  apply h.preserve (Q := fun t => t = tag r) _ rfl
  rintro _ _ rfl p
  cases p with
  | app a b =>
    cases a
    cases b with | lam a b => cases a; cases b; rfl

theorem unique (d : R P (pair e r Γ V U) call T) : T = up (tag r) := by
  have l := below (.cons (step e r V) .nil) d
  apply l.preserve (Q := fun t => t = up (tag r)) _ rfl
  rintro _ _ rfl p
  cases p with
  | app a b =>
    cases a
    cases b with | lam a b => cases a; cases b; rfl

variable (g : Gate P e q r)

include g

theorem forms (v : R P Γ V (sort q)) : R P Γ (K e r V) (sort e) := by
  have a := (valid v).sorts g.start
  have b := Has.prod a (.wk v a) g.left
  exact .prod b (.wk ((valid v).sorts g.base) b) g.self

private theorem kType {t : S} (v : R P Γ V (sort q)) (u : R P Γ U (sort t)) :
    R P (up U :: outer e r Γ V) (var 1) (K e r (up (up V))) := by
  have k := forms g v
  have t := Has.wk (.start k) (.wk u k)
  change R P _ _ (up (up (K e r V))) at t
  simp only [up, K, ren, ren_ren] at t ⊢
  exact t

private theorem buildTag {X L : Tm S} {t : S} (v : R P Γ V (sort q))
    (a : R P Γ U (sort t)) (x : R P Γ X (sort q)) (d : Red U X)
    (b : Red V L) (c : Red X L) :
    R P (up U :: outer e r Γ V) (tag r) (sort e) := by
  have k := forms g v
  have z := Has.wk a k
  have s := (valid (Has.start z)).sorts g.start
  have y := Has.reduce rfl (Has.start z) ((d.ren Nat.succ).ren Nat.succ)
  have t := Has.abs (.wk y s) (.prod s (.wk (.wk (.wk x k) z) s) g.left)
  exact .app (B := sort e) (.reduce rfl (kType g v a)
      (.pi (.pi .refl (((b.ren Nat.succ).ren Nat.succ).ren Nat.succ)) .refl))
    (.reduce rfl t (.pi .refl (((c.ren Nat.succ).ren Nat.succ).ren Nat.succ)))

theorem declaration (v : R P Γ V (sort q)) : R P (outer e r Γ V) (W e r V) (sort e) := by
  have k := forms g v
  have y := Has.wk v k
  have t := buildTag g v v v .refl .refl .refl
  have f := Has.abs (.prod y t g.right)
    (.prod k (.wk ((valid k).sorts g.base) k) g.self)
  exact .app (B := sort e) (.wk f k) (.start k)

theorem input (v : R P Γ V (sort q)) (u : R P Γ U (sort e)) (c : Conv V U) :
    R P (pair e r Γ V U) call (up (tag r)) :=
  initial (declaration g v) (.wk u (forms g v)) (.cons (step e r V) .nil)
    (Spines.convRen c Nat.succ)

omit g in
private theorem remove {Z : Tm S} (a : Valid P .only Γ)
    (d : ∃ T, Red (up U) T ∧ R P (Z :: Γ) T (sort q)) :
    ∃ T, Red U T ∧ R P Γ T (sort q) := by
  obtain ⟨T, h, t⟩ := d
  have w := h.ren Nat.pred
  unfold up at w
  rw [Thin.lower] at w
  exact ⟨_, w, Thin.drop a t h⟩

/-- Invert an arbitrary assignment, including weakening and all final reductions.
    No inhabitant of U or K is needed to discharge the three extra positions. -/
theorem extract (v : R P Γ V (sort q)) (u : R P Γ U (sort e))
    (t : R P (up U :: outer e r Γ V) (tag r) T) :
    ∃ X, Red U X ∧ R P Γ X (sort q) := by
  obtain ⟨_, _, _, f, _⟩ := Pair.appInv t
  obtain ⟨_, _, _, b, w⟩ := Repair.generation f
  obtain ⟨_, _, a, h, z⟩ := Pair.form w
  cases Uniqueness.view (Subject.sound a) with
  | ax ax c =>
    cases Uniqueness.sortEq c
    cases g.only ax
    cases g.force z
    have k := forms g v
    have l := (valid k).extend k
    have m := l.extend (.wk u k)
    exact remove (Z := K e r V) (valid u) (remove (Z := up U) l
      (remove (Z := sort r) m ⟨_, Pair.varInv b (.succ .zero), h⟩))

theorem exactTest (v : R P Γ V (sort q)) (u : R P Γ U (sort e)) (c : Conv V U) :
    Answer P (outer e r Γ V) (W e r V) (up U) ↔ ∃ X, Red U X ∧ R P Γ X (sort q) := by
  rw [answer (declaration g v) (.wk u (forms g v)) (.cons (step e r V) .nil)
    (Spines.convRen c Nat.succ)]
  constructor
  · rintro ⟨_, _, d, h⟩
    cases normal d
    exact extract g v u h
  · rintro ⟨_, d, x⟩
    obtain ⟨_, l, m⟩ := (c.trans (.red d)).join
    exact ⟨_, e, .refl, buildTag g v u x d l m⟩

end FrontierResearch.PairWitness
