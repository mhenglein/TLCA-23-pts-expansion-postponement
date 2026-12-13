import FrontierResearch.Retraction

namespace FrontierResearch.Feedback
open Tm Regular Descent FrontierResearch.Stream TypeEquation Retraction
open Delay (P star)

variable {k : Mode} {Γ : List Term} {H J B F Z : Term}

-- ΠT:★. (T→T) → T
def endAt : Term := pi (var 0) (var 1)
def poly : Term := pi star (pi endAt (var 1))

theorem polySorted (v : Valid P k Γ) : Has P k Γ poly star := by
  have s : Has P k Γ star star := v.sorts trivial
  have a : Has P k (star :: Γ) (var 0) star := .start s
  have e : Has P k (star :: Γ) endAt star := .prod a (.wk a a) trivial
  exact .prod s (.prod (u := ()) e (.wk a e) trivial) trivial

-- λA.λa.λu.λT.λf. f ((u a) A a u T f).
def inside : Term :=
  app (var 0) (app (app (call (app (var 2) (var 3)) (var 4) (var 3) (var 2)) (var 1)) (var 0))
def diag (J : Term) := pack J (lam star (lam endAt inside))
def fixTerm (J : Term) := outer J (diag J)

private theorem lastTwo (g : Has P k Γ inner poly) :
    Has P k Γ (lam star (lam endAt inside)) poly := by
  have s : Has P k Γ star star := (valid g).sorts trivial
  have t : Has P k (star :: Γ) (var 0) star := .start s
  have e : Has P k (star :: Γ) endAt star := .prod t (.wk t t) trivial
  have funTy : Has P k (endAt :: star :: Γ) (var 0) (pi (var 1) (var 2)) := .start e
  have ty : Has P k (endAt :: star :: Γ) (var 1) star := .wk t e
  have v := Has.app (Has.app (Has.wk (Has.wk g s) e) ty) funTy
  have b : Has P k (endAt :: star :: Γ) inside (var 1) := .app funTy v
  have r : Has P k (star :: Γ) (pi endAt (var 1)) star := .prod e (.wk t e) trivial
  exact .abs (.abs b r) (polySorted (valid g))

theorem fixType (h : Has P k [] J star) (p : Red J (form J poly)) :
    Has P k [] (fixTerm J) poly := by
  have r := polySorted (valid h)
  have s : Solves k J poly := ⟨h, .red p⟩
  exact outerType s r (packed h r (lastTwo (innerType s r (.inr p))))

private theorem diagClosed (h : Closed J) : Closed (diag J) := by
  intro σ
  simp only [diag, pack, param, inside, endAt, call, star, sub, lift, ren, h _]

/-- An exact unfolding for arbitrary raw arguments. Neither argument
    needs to be closed, typable or in normal form. -/
theorem unfold (h : Closed J) (T f : Term) :
    Red (app (app (fixTerm J) T) f) (app f (app (app (fixTerm J) T) f)) := by
  let d := diag J
  have z : Closed d := diagClosed h
  have i : Closed (ident J) := by
    intro σ
    simp only [ident, sub, lift, h _]
  change Red (app (app (call (pack J (lam star (lam endAt inside))) J d (ident J)) T) f)
    (app f (app (app (outer J d) T) f))
  unfold call pack
  apply Red.trans (.app (.app (.app (.app .beta .refl) .refl) .refl) .refl)
  apply Red.trans (.app (.app (.app .beta .refl) .refl) .refl)
  apply Red.trans (.app (.app .beta .refl) .refl)
  apply Red.trans (.app .beta .refl)
  refine Red.trans .beta ?_
  have cancel : sub (single f) (ren Nat.succ T) = T := inst_ren_succ T f
  simp only [inside, call, inst, sub, lift, single, ren, h _, z _, i _, h.renames, z.renames,
    i.renames, cancel]
  exact .app .refl (.app (.app (.app (.app (.app .beta .refl) .refl) .refl) .refl) .refl)

def Equation (k : Mode) := ∃ H, Solves k H star

/-- Even just a fixed point for each separately chosen closed F. -/
def AtStar (k : Mode) :=
  ∀ F, Has P k [] F Endo → ∃ X, Has P k [] X star ∧ Conv X (app F X)

def Uniform (k : Mode) :=
  ∃ Z, Has P k [] Z poly ∧
    ∀ T f, Red (app (app Z T) f) (app f (app (app Z T) f))

theorem necessary (a : AtStar k) : Equation k := by
  obtain ⟨x, d, p⟩ := a _ (operatorType (starType k))
  exact ⟨_, d, p.trans (.red (operatorStep (closed d) closedStar))⟩

theorem uniform (e : Equation k) : Uniform k := by
  obtain ⟨_, s⟩ := e
  obtain ⟨_, h, p⟩ := changeResult s (polySorted (valid s.1))
  exact ⟨_, fixType h p, unfold (closed h)⟩

theorem atStar (a : Uniform k) : AtStar k := by
  obtain ⟨Z, h, p⟩ := a
  intro F f
  have d : Has P k [] (app (app Z star) F) star := .app (.app h (starType _)) f
  exact ⟨_, d, .red (p star F)⟩

theorem equivalence (k : Mode) : (Equation k ↔ Uniform k) ∧ (AtStar k ↔ Uniform k) :=
  ⟨⟨uniform, fun z => necessary (atStar z)⟩, ⟨fun g => uniform (necessary g), atStar⟩⟩

end FrontierResearch.Feedback
