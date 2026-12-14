import FrontierResearch.PrefixRigid

namespace FrontierResearch.PrefixCalls.Control
open Tm Regular DelayedTree BareResult Probe
open HeadCall (CanType)
universe u
variable {S : Type u} {P : Spec S} {e : S} {X : Tm S}

-- The prefix v:e, f:v → e, z:v, d:e is now bound inside the annotation.
def close (e : S) (t : Tm S) :=
  pi (sort e) (pi (pi (var 0) (sort e)) (pi (var 1) (pi (sort e) t)))
def wide (e : S) := close e W
def slim (e : S) := close e V

theorem step (e : S) : Red (wide e) (slim e) :=
  .pi .refl (.pi .refl (.pi .refl (.pi .refl (.beta (b := app (var 3) (var 0))))))

theorem locked (e : S) : Rigid 0 (wide e) :=
  Rigid.pi .sort (Rigid.pi (.prod .var .sort) (Rigid.pi .var (Rigid.pi .sort (bound (by decide)))))

theorem unstable (e : S) : ¬ Stable (some 0) (wide e) := by
  intro h; cases Stable.normal h (step e)

theorem noJoin (e : S) : ¬ ∃ Y, Walk 0 (wide e) Y ∧ Red (slim e) Y := by
  rintro ⟨Y,c,d⟩
  have b : Bare (slim e) :=
    .prod .sort (.prod (.prod .var .sort) (.prod .var (.prod .sort (.app .var .var))))
  cases Rigid.walk (locked e) c
  cases b.fixed d

private theorem form {Γ : List (Tm S)} {A b : Tm S} (r : ContextInput.Rules P e)
    (d : R P (A :: Γ) b (sort e)) : R P Γ (pi A b) (sort e) := by
  obtain ⟨_,g⟩ := ProductHead.previous d
  exact .prod g d (r.rule _)

theorem formation (r : ContextInput.Rules P e) :
    R P [] (wide e) (sort e) ∧ R P [] (slim e) (sort e) := by
  have d := (DelayedTree.Control.exampleFor r).2.1
  exact ⟨form r (form r (form r (form r d))),
    form r (form r (form r (form r ((probe (by decide : 0 ≤ 3)).sorting d))))⟩

-- f : wide → e, z : X, d : e. Use the same call and wrapper for both X.
def frame (e : S) (X : Tm S) := [sort e, X, pi (wide e) (sort e)]

def Example (P : Spec S) (e : S) (X : Tm S) :=
    R P (frame e X) (wrapped e (wide e)) (sort e) ∧
    R P (frame e X) (call (wide e)) (sort e) ∧
    Erasing.One (call (wide e)) V ∧
    (∀ Y Z, ¬ Walk 0 (wrapped e (wide e)) (pi Y Z)) ∧
    (∀ Z : Tm S, Red V Z → ¬ Walk 0 (call (wide e)) Z) ∧
    CanType P (wrapped e (wide e) :: frame e X) (SortArgument.five e)

private theorem typed (r : ContextInput.Rules P e) (g : R P [] X (sort e))
    (cl : X.ren Nat.succ = X) (l : Red (wide e) X) :
    Example P e X ∧ R P (frame e X) (var 1) X := by
  have s : R P [] (sort e) (sort e) := .ax r.ax
  have a := (formation r).1
  have k := Has.prod a (.wk s a) (r.rule _)
  have x := Has.wk g k
  rw [cl] at x
  have y := (valid (Has.start x)).sorts r.ax
  have z := Has.wk (.start x) y
  rw [cl,cl] at z
  have d : R P (frame e X) (wide e) (sort e) := .wk (.wk (.wk a k) x) y
  have f : R P (frame e X) (var 2) (pi (wide e) (sort e)) := .wk (.wk (.start k) x) y
  have j : R P (frame e X) V (sort e) := .app (B := sort e) (.reduce rfl f (.pi l .refl)) z
  have b : R P (wide e :: frame e X) (app (var 3) (var 0)) (sort e) :=
    .app (B := sort e) (.wk f d) (.start d)
  have u := (valid z).sorts r.ax
  have p := Has.prod d (.wk u d) (r.rule _)
  have q := Has.prod (.wk u d) (.wk b (.wk u d)) (r.rule _)
  have w : R P (frame e X) (wrapped e (wide e)) (sort e) :=
    .app (B := sort e) (.reduce rfl (.abs q p) (.pi l .refl)) z
  have i : R P (frame e X) (call (wide e)) (sort e) :=
    .app (B := sort e) (.reduce rfl (.abs b p) (.pi l .refl)) z
  refine ⟨⟨w,i,.beta (b := app (var 3) (var 0)),?_,?_,?_⟩,z⟩
  · intro Y Z c; cases Rigid.walk (Rigid.wrapped (locked e) (unstable e) e) c
  · intro Z g c; cases neutral g; cases Rigid.walk (Rigid.call (locked e) (unstable e)) c
  · have m := SortArgument.applyAtSort r w (PairWitness.root _ _ _ _).red
    have t := (valid m).sorts r.ax
    exact ⟨_,.abs (.wk m t) (.prod t (.wk (.wk j w) t) (r.rule _))⟩

theorem accepts (r : ContextInput.Rules P e) :
    Example P e (wide e) ∧ Match P (frame e (wide e)) (wide e) (var 1) := by
  obtain ⟨d,g⟩ := typed r (formation r).1 rfl .refl
  exact ⟨d,_,_,.refl,.nil,g⟩

theorem remains (r : ContextInput.Rules P e) :
    Example P e (slim e) ∧ ¬ Match P (frame e (slim e)) (wide e) (var 1) := by
  refine ⟨(typed r (formation r).2 rfl (step e)).1,?_⟩
  rintro ⟨_,_,l,c,h⟩
  cases Bare.var.fixed l
  exact noJoin e ⟨_,c,Pair.varInv h (.succ .zero)⟩

-- The existential reduct in Match makes a difference even at one variable.
def argument (e : S) := app (lam (slim e) (var 0)) (var 0)

private theorem result {Γ : List (Tm S)} {A a T : Tm S}
    (h : R P Γ (app (lam A (var 0)) a) T) : Red A T := by
  obtain ⟨_,_,f,_,l⟩ := Pair.appInv h
  obtain ⟨_,_,p,g,_⟩ := Repair.generation f
  obtain ⟨_,_,eq,_,k⟩ := p.pi_inv
  cases eq
  have v := ((Pair.varInv g .zero).trans k).sub (single a)
  change Red ((A.ren Nat.succ).inst a) _ at v
  rw [inst_ren_succ] at v
  exact v.trans l

theorem reductNeeded (r : ContextInput.Rules P e) :
    R P [wide e] (app (lam (wide e) (var 0)) (argument e)) (wide e) ∧
    Match P [wide e] (wide e) (argument e) ∧
    ¬ ∃ T, Walk 0 (wide e) T ∧ R P [wide e] (argument e) T := by
  obtain ⟨d,g⟩ := formation r
  have a : R P [wide e] (wide e) (sort e) := .wk d d
  have c : R P [wide e] (slim e) (sort e) := .wk g d
  have z : R P [wide e] (var 0) (wide e) := .start d
  have j : R P [wide e] (argument e) (slim e) :=
    .app (B := slim e) (.abs (.start c) (.prod c (.wk c c) (r.rule _)))
      (.reduce rfl z (step e))
  have f : R P [wide e] (lam (wide e) (var 0)) (pi (slim e) (wide e)) :=
    .reduce rfl (.abs (.start a) (.prod a (.wk a a) (r.rule _))) (.pi (step e) .refl)
  refine ⟨.app (B := wide e) f j,⟨_,_,.beta (b := var 0),.nil,z⟩,?_⟩
  rintro ⟨_,w,t⟩
  exact noJoin e ⟨_,w,result t⟩

end FrontierResearch.PrefixCalls.Control
