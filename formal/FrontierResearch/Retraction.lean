import FrontierResearch.TypeEquation

/-! Use the very argument that acts as the function. The three-argument
    body and the call which supplies the identity have the same length
    convention as Slot.repeated. -/
namespace FrontierResearch.Retraction
open Tm Regular Descent FrontierResearch.Stream TypeEquation
open Delay (P star)
variable {k : Mode} {H B b d F : Term}

def Endo : Term := pi star star
def Solves (k : Mode) (H B : Term) := Has P k [] H star ∧ Conv H (form H B)

def ctx (H : Term) := [param H, var 0, star]
def inner : Term := call (app (var 0) (var 1)) (var 2) (var 1) (var 0)
def pack (H b : Term) := lam star (lam (var 0) (lam (param H) b))
def outer (H d : Term) := call d H d (ident H)

theorem starType (k : Mode) : Has P k [] star star := .ax trivial

theorem idType (h : Has P k [] H star) : Has P k [] (ident H) (pi H H) := by
  have u := Has.start h
  rw [(closed h).renames] at u
  exact .abs u (arrowOf h h (closed h))

/-- u a A a u, under A:★, a:A, u:A→H. -/
theorem innerType (s : Solves k H B) (r : Has P k [] B star)
    (z : Stable B ∨ Red H (form H B)) :
    Has P k (ctx H) inner B := by
  have h := s.1
  have c := closed h
  have a : Has P k [star] (var 0) star := .start (starType _)
  have t : Has P k [var 0, star] (param H) star :=
    arrowOf (.wk a a) (inContext h ((valid a).extend a) closedStar) c
  have u := Has.start t
  rw [param, ren, c.renames] at u
  have x : Has P k (ctx H) (var 1) (var 2) := .wk (.start a) t
  have g : Has P k (ctx H) (var 2) star := .wk (.wk a a) t
  have v := applyClosed u x c
  rcases z with fixed | path
  · exact run h r fixed ⟨_, v, s.2⟩ g (near x) u
  have w : Has P k (ctx H) (app (var 0) (var 1)) (form H B) := by
    cases k with
    | ordinary => exact .conv rfl v (forms h r (valid v)) (.red path)
    | only => exact .reduce rfl v path
  exact visible c (closed r) w g (near x) u

theorem packed (h : Has P k [] H star) (r : Has P k [] B star)
    (t : Has P k (ctx H) b B) : Has P k [] (pack H b) (form H B) := by
  have a : Has P k [star] (var 0) star := .start (starType _)
  have u : Has P k [var 0, star] (param H) star :=
    arrowOf (.wk a a) (inContext h ((valid a).extend a) closedStar) (closed h)
  have v := arrowOf u (inContext r (valid u) closedStar) (closed r)
  have w : Has P k [star] (body H B) star := .prod a v trivial
  exact .abs (.abs (.abs t v) w) (.prod (starType _) w (u := ()) trivial)

/-- d H d (λx:H.x). The second argument d is assigned form H B,
    which is only known to be convertible to the expected type H. -/
theorem outerType (s : Solves k H B) (r : Has P k [] B star)
    (v : Has P k [] d (form H B)) : Has P k [] (outer H d) B :=
  visible (closed s.1) (closed r) v s.1 ⟨_, v, s.2.symm⟩ (idType s.1)

def step (H F : Term) := pack H (app F inner)
def point (H F : Term) := outer H (step H F)

theorem stepType (s : Solves k H star) (f : Has P k [] F Endo) :
    Has P k [] (step H F) (form H star) := by
  have g := innerType s (starType _) (.inl stableStar)
  exact packed s.1 (starType _)
    (applyClosed (inContext f (valid g) (closedStar.prod closedStar)) g closedStar)

theorem pointType (s : Solves k H star) (f : Has P k [] F Endo) :
    Has P k [] (point H F) star :=
  outerType s (starType _) (stepType s f)

/-- Contract just the administrative redexes. All copies of d are
    literally the same expression, annotations included. -/
theorem pointStep (h : Closed H) (f : Closed F) :
    Red (point H F) (app F (point H F)) := by
  have g : Closed (step H F) := by
    intro σ
    simp only [step, pack, param, inner, call, star, sub, lift, ren, h _, f _]
  let d := step H F
  change Red (call (pack H (app F inner)) H d (ident H)) (app F (outer H d))
  unfold call pack
  apply Red.trans (.app (.app .beta .refl) .refl)
  apply Red.trans (.app .beta .refl)
  refine Red.trans .beta ?_
  have z : Closed d := g
  simp only [inner, call, inst, sub, lift, single, ren, h _, f _, z _, h.renames, z.renames]
  exact .app .refl (.app (.app (.app .beta .refl) .refl) .refl)

-- λX:★. ΠA:★. Πa:A. (A→X) → B
def operator (B : Term) := lam star (form (var 3) B)

theorem operatorType (r : Has P k [] B star) : Has P k [] (operator B) Endo := by
  have x : Has P k [star] (var 0) star := .start (starType _)
  have s : Has P k [star] star star := (valid x).sorts trivial
  have a : Has P k [star, star] (var 0) star := .start s
  have w : Has P k [var 0, star, star] (var 1) star := .wk a a
  have t : Has P k [var 1, var 0, star, star] (var 3) star := .wk (.wk (.wk x s) a) w
  have u : Has P k [var 0, star, star] (param (var 3)) star := .prod w t trivial
  have l := arrowOf u (inContext r (valid u) closedStar) (closed r)
  have v : Has P k [star, star] (body (var 3) B) star := .prod a l trivial
  exact .abs (.prod s v trivial) (arrowOf (starType _) (starType _) closedStar)

theorem operatorStep (h : Closed H) (b : Closed B) : Red (app (operator B) H) (form H B) := by
  refine Red.trans .beta ?_
  simp only [form, body, param, star, inst, sub, lift, single, b _, h.renames]
  exact .refl

/-- An equation by conversion at ★ yields a single type unfolding
    by directed reduction, even for a different closed return type. -/
theorem changeResult (s : Solves k H star) (r : Has P k [] B star) :
    ∃ J, Has P k [] J star ∧ Red J (form J B) := by
  have f := operatorType r
  have j := pointType s f
  exact ⟨_, j, (pointStep (closed s.1) (closed f)).trans (operatorStep (closed j) (closed r))⟩

end FrontierResearch.Retraction
