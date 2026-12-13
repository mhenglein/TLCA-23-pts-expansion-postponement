import FrontierResearch.Forcing

namespace FrontierResearch.Stream
open Tm Regular Delay Descent Forcing
variable {W B A U V m T X C : Term} {Γ : List Term} {j k : Nat}

/-- These templates take closed parameters. -/
def Closed (W : Term) := ∀ σ, W.sub σ = W
def dom (W B : Term) := pi W (pi star B)
def cont (W B : Term) := pi (pi W B) star
def test (W B : Term) :=
  pi (cont W B) (app (var 0) (lam W (app (app (var 2) (var 0)) star)))
def ident (W : Term) := lam W (var 0)
def next (W B : Term) :=
  app (lam (dom W B) (pi star ((test W B).ren Nat.succ))) (ident W)
def other (W B : Term) :=
  app (lam (dom W B) (test W B)) (ident W)
def out (W B : Term) := pattern (cont W B) W W

theorem Closed.renames (c : Closed W) (ρ : Nat → Nat) : W.ren ρ = W := by
  rw [ren_as_sub, c _]

theorem Closed.inst (c : Closed W) (a : Term) : W.inst a = W := c _

theorem Closed.prod (x : Closed W) (y : Closed B) : Closed (pi W B) := by
  intro σ; rw [sub, x _, y _]

theorem closedStar : Closed star := fun _ => rfl

theorem closedNext (x : Closed W) (y : Closed B) : Closed (next W B) := by
  intro σ
  simp only [next, dom, test, cont, ident, star, sub, ren, x.renames, y.renames,
    x _, y _, lift, under]

theorem closedOther (x : Closed W) (y : Closed B) : Closed (other W B) := by
  intro σ
  simp only [other, dom, test, cont, ident, star, sub, x _, y _, lift, ren]

theorem closedOut (x : Closed W) (y : Closed B) : Closed (out W B) := by
  intro σ
  simp only [out, pattern, cont, star, sub, x _, y _, lift]

theorem contract (x : Closed W) (y : Closed B) :
    (test W B).inst (ident W) = out W B := by
  simp only [inst, test, cont, ident, out, pattern, star, sub, x _, y _, lift, single,
    ren, under, x.renames]

theorem contractPi (x : Closed W) (y : Closed B) :
    (pi star ((test W B).ren Nat.succ)).inst (ident W) = pi star (out W B) := by
  change pi star (((test W B).ren Nat.succ).sub (lift (single (ident W)))) = _
  rw [sub_ren_succ, ← inst, contract x y, (closedOut x y).renames]

theorem head (x : Closed W) (y : Closed B) : Red (next W B) (pi star (out W B)) := by
  rw [← contractPi x y]; exact .beta

theorem tail (x : Closed W) (y : Closed B) : Red (other W B) (out W B) := by
  rw [← contract x y]; exact .beta

/-- Every product exposure is below the immediate contractum. -/
theorem belowHead (x : Closed W) (y : Closed B) (d : Red (next W B) (pi A T)) :
    Red (out W B) T := by
  obtain ⟨_, _, p, q, h⟩ := Root.fromApp d
  rcases h with eq | ⟨_, _, rfl, r⟩
  · cases eq
  obtain ⟨_, _, eq, _, b⟩ := Root.fromLam p
  cases eq
  have a := ((b.sub (single (ident W))).trans (Root.arg _ q)).trans r
  change Red ((pi star ((test W B).ren Nat.succ)).inst (ident W)) _ at a
  rw [contractPi x y] at a
  obtain ⟨_, _, e, _, c⟩ := a.pi_inv
  cases e; exact c

theorem deeper (x : Closed W) (y : Closed B) (d : Deep k W) : Deep (k+1) (next W B) := by
  intro σ A T a C j p q t
  rw [closedNext x y _] at p
  have u : Red ((out W B).inst a) C :=
    ((belowHead x y p).sub (single a)).trans q
  rw [(closedOut x y).inst] at u
  exact force d d u t

private theorem weaken (h : R P Γ m T) (x : Closed m) (y : Closed T)
    (w : R P Γ W star) : R P (W :: Γ) m T := by
  have g := Has.wk h w
  rw [x.renames, y.renames] at g
  exact g

private theorem localVar (w : R P Γ W star) (x : Closed W) :
    R P (W :: Γ) (var 0) W := by
  have g := Has.start w
  rw [x.renames] at g
  exact g

theorem arrow (v : R P Γ V star) (u : R P Γ U star) (y : Closed U) :
    R P Γ (pi V U) star := .prod v (weaken u y closedStar v) trivial

private theorem call {f a : Term} (g : R P Γ f (pi W B)) (h : R P Γ a W) (y : Closed B) :
    R P Γ (app f a) B := by
  have a₀ := Has.app g h
  rw [y.inst] at a₀; exact a₀

theorem identity (w : R P Γ W star) (x : Closed W) :
    R P Γ (ident W) (pi W W) :=
  .abs (localVar w x) (arrow w w x)

private theorem joined {F : Term} (f : R P [] F (pi (dom W B) star))
    (w : R P [] W star) (x : Closed W)
    (p : Red W (pi star T)) (q : Red B T) :
    R P [] (app F (ident W)) star := by
  have u : Red (dom W B) (pi W (pi star T)) := .pi .refl (.pi .refl q)
  have v : Red (pi W W) (pi W (pi star T)) := .pi .refl p
  exact call (.reduce rfl f (.pi u .refl)) (.reduce rfl (identity w x) v) closedStar

private theorem testSorted (x : Closed W) (y : Closed B)
    (w : R P [] W star) (b : R P [] B star) :
    R P [] (dom W B) star ∧ R P [dom W B] (test W B) star := by
  have s : R P [] star star := .ax trivial
  have dc : Closed (dom W B) := x.prod (closedStar.prod y)
  have kc : Closed (cont W B) := (x.prod y).prod closedStar
  have d : R P [] (dom W B) star := arrow w (arrow s b y) (closedStar.prod y)
  have k : R P [dom W B] (cont W B) star :=
    weaken (arrow (arrow w b y) s closedStar) kc closedStar d
  let Δ := [cont W B, dom W B]
  have w' : R P Δ W star := weaken (weaken w x closedStar d) x closedStar k
  have b' : R P Δ B star := weaken (weaken b y closedStar d) y closedStar k
  have u : R P (W :: Δ) (var 2) (dom W B) := by
    have r := Has.wk (Has.wk (localVar d dc) k) w'
    rw [dc.renames, dc.renames] at r
    exact r
  have h := localVar w' x
  have z : R P (W :: Δ) star star := (valid h).sorts trivial
  have a := call (call u h (closedStar.prod y)) z y
  have l := Has.abs a (arrow w' b' y)
  exact ⟨d, .prod k (call (localVar k kc) l closedStar) trivial⟩

theorem typed (x : Closed W) (y : Closed B) (w : R P [] W star) (b : R P [] B star)
    (p : Red W (pi star T)) (q : Red B T) :
    R P [] (next W B) star ∧ R P [] (other W B) star := by
  obtain ⟨d, h⟩ := testSorted x y w b
  have s : R P [] star star := .ax trivial
  have z : R P [dom W B] star star := .wk s d
  have f : R P [dom W B] (pi star ((test W B).ren Nat.succ)) star :=
    .prod z (.wk h z) trivial
  exact ⟨joined (.abs f (arrow d s closedStar)) w x p q,
    joined (.abs h (arrow d s closedStar)) w x p q⟩

/-- A sorted child result gives an equally explicit sorted parent result. -/
theorem sortedOut (x : Closed W) (y : Closed B) (z : Closed T)
    (w : R P [] W star) (b : R P [] B star) (t : R P [] T star)
    (p : Red W (pi star T)) (q : Red B T) (c : Trace j T) :
    R P [] (out W B) star ∧ Trace (j+1) (out W B) := by
  have s : R P [] star star := .ax trivial
  have kc : Closed (cont W B) := (x.prod y).prod closedStar
  have k : R P [] (cont W B) star := arrow (arrow w b y) s closedStar
  have w' := weaken w x closedStar k
  have t' := weaken t z closedStar k
  have h := localVar w' x
  have s' : R P [W,cont W B] star star := (valid h).sorts trivial
  have f := call (identity (weaken w' x closedStar w') x) h x
  have a := call (.reduce rfl f p) s' z
  have l := Has.abs a (arrow w' t' z)
  have g : R P [cont W B] (var 0) (pi (pi W T) star) :=
    .reduce rfl (localVar k kc) (.pi (.pi .refl q) .refl)
  exact ⟨.prod k (call g l closedStar) trivial, .pi (.app (.lam a (.pi c)))⟩

end FrontierResearch.Stream
