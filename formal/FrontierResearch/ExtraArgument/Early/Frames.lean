import FrontierResearch.ExtraArgument.Early.Iterate

namespace FrontierResearch.ExtraArgument.Early
open Tm Regular Literal
open Delay (P)
open PairWitness (up)
variable {φ : Env} {Γ : List Raw}

def indices (φ : Env) : Frame :=
  ⟨φ 1, app (φ 2) (var 0), read φ (d (var 1)), read φ (d' (var 1) (var 0))⟩

def predicates (φ : Env) : Frame :=
  ⟨read φ (L U U'), read φ (M U U' (var 0)),
    read φ (plus (var 1)), read φ (plus (var 0))⟩

theorem xReady (g : Means table φ) (v : Valid P .only Γ) : (indices φ).Ready Γ := by
  have h : R P [] (read φ (funX (a2 (funX s) (d (var 1)) (d' (var 1) (var 0)))))
      (read φ (allX s)) :=
    sound (Γ := []) (k := 26) g ⟨fun t => .ax t, fun l => by cases l⟩ rfl
  have w := TypeEquation.inContext h v (TypeEquation.closed (sortedOf h))
  have eq : read φ s = star := g.star
  unfold Frame.Ready
  rw [← eq]
  unfold Frame.wrap up
  change R P Γ (lam _ (lam _ (app (app (((read φ (funX s)).ren Nat.succ).ren Nat.succ) _) _))) _
  rw [← readRen g.closed, ← readRen g.closed]
  exact w

theorem pReady (g : Means table φ) (v : Valid P .only Γ) : (predicates φ).Ready Γ := by
  have h : R P [] (read φ (funP (a2 (funP s) (plus (var 1)) (plus (var 0)))))
      (read φ (allP s)) :=
    sound (Γ := []) (k := 28) g ⟨fun t => .ax t, fun l => by cases l⟩ rfl
  have w := TypeEquation.inContext h v (TypeEquation.closed (sortedOf h))
  have eq : read φ s = star := g.star
  unfold Frame.Ready
  rw [← eq]
  unfold Frame.wrap up
  change R P Γ (lam _ (lam _ (app (app (((read φ (funP s)).ren Nat.succ).ren Nat.succ) _) _))) _
  rw [← readRen g.closed, ← readRen g.closed]
  exact w

private theorem projection (g : Means table φ) (v : Valid P .only Γ)
    {σ} (h : Supply Γ σ) (i : Nat) : Loose Γ (subst φ σ (proj (var i))) := by
  unfold subst proj a4 a2 U U' tau tau'
  simp only [Literal.read, sub, g.closed _ _]
  exact .app (.app (.app (.app (h i) (.typed (closedName g v (by decide))))
    (.typed (closedName g v (by decide)))) (.typed (closedName g v (by decide))))
    (.typed (closedName g v (by decide)))

theorem xSupply (g : Means table φ) (v : Valid P .only Γ) (n : Nat) :
    Supply Γ ((indices φ).power n) := by
  induction n with
  | zero => exact fun i => .variableAt i
  | succ n ih =>
    intro i
    rw [Frame.next]
    rcases i with _|_|i
    · change Loose Γ ((app (app (φ 4) (read φ (proj (var 1)))) (read φ (proj (var 0)))).sub _)
      rw [sub, sub, g.closed _ _]
      exact .app (.app (.typed (closedName g v (by decide))) (projection g v ih 1)) (projection g v ih 0)
    · change Loose Γ ((app (φ 3) (read φ (proj (var 1)))).sub _)
      rw [sub, g.closed _ _]
      exact .app (.typed (closedName g v (by decide))) (projection g v ih 1)
    · exact ih _

theorem readPlus (g : Means table φ) (m : Code) :
    read φ (plus m) = (indices φ).wrap (read φ m) := by
  unfold plus funX twice a2 up
  simp only [Literal.read, readRen g.closed]
  rfl

theorem readStep (g : Means table φ) (m : Code) :
    read φ (step m) = (predicates φ).wrap (read φ m) := by
  unfold step funP twice a2 up
  simp only [Literal.read, readRen g.closed]
  rfl

private theorem wrapSub (g : Means table φ) (σ : Nat → Raw) (m : Raw) :
    ((indices φ).wrap m).sub σ = (indices φ).wrap (m.sub σ) := by
  simp only [Frame.wrap, indices, d, d', proj, tau, tau', U, U', a4, a2, Literal.read,
    up, sub, sub_ren_succ, g.closed _ _, lift, ren]

private theorem lifted (g : Means table φ) (i : Nat) (hi : i = 0 ∨ i = 1) (n : Nat) :
    (predicates φ).power n i = (indices φ).iter (var i) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have eq : (predicates φ).rep i = (indices φ).wrap (var i) := by
      rcases hi with rfl | rfl <;> exact readPlus g _
    rw [Frame.next, eq, wrapSub g]
    change (indices φ).wrap ((predicates φ).power n i) = _
    rw [ih]; rfl

theorem pSupply (g : Means table φ) (v : Valid P .only Γ) (n : Nat) :
    Supply ((predicates φ).ctx Γ) ((predicates φ).power n) := by
  have t := (pReady g v).valid
  have f := xReady g t
  have z := xSupply g f.valid
  intro i
  rcases i with _|_|i
  · rw [lifted g _ (.inl rfl)]
    have d := t.vars (.zero (A := read φ (M U U' (var 0))))
    rw [← readRen g.closed] at d
    let b := pow (a2 (var 3) (var 1) (var 0))
    have a : R P ((predicates φ).ctx Γ) (var 0) ((indices φ).ty (read φ b)) := d
    exact .typed ⟨_, Frame.iterate f a (checked g (k := 10) rfl) z n⟩
  · rw [lifted g _ (.inr rfl)]
    have d := t.vars (.succ (.zero (A := read φ (L U U'))))
    rw [← readRen g.closed, ← readRen g.closed] at d
    have a : R P ((predicates φ).ctx Γ) (var 1) ((indices φ).ty (read φ s)) := d
    exact .typed ⟨_, Frame.iterate f a (checked g (k := 3) rfl) z n⟩
  · rw [Frame.fixed]; exact .variableAt _

end FrontierResearch.ExtraArgument.Early
