import FrontierResearch.ActualIdentityFirst

namespace FrontierResearch.ActualIdentity
open Tm Regular
open ExtraArgument.Fixed (NF)
open NormalTelescope (Rules Tel Blocks prod seven sevenNF system wrap)
open NormalReturn (arr)
open SingleChange (SomeSort)
open ClosedReturn (Lost)
open HeadCall (CanType Recover)
universe u
variable {S : Type u} {P : Spec S} {Γ Z : List (Tm S)} {e p : S} {T m Y A C I f g E : Tm S}
  {σ : Nat → Tm S} {lo i : Nat} {q : Tm S} {b a V X : Tm S} {n : Nat} {F G : Tm S → Prop}

def Exact (P : Spec S) (e : S) (lo : Nat) :=
  ∃ Z Γ σ X V, Tel P Z ∧ Blocks P Z Γ σ ∧ lo < Γ.length ∧ 2 ≤ Γ.length ∧
    R P Z (seven e) (sort e) ∧ (seven e).sub σ = seven e ∧
    let Y := prod Z (seven e)
    let A := old Z (seven e)
    let W := wrap e (useAt Z Γ σ (hvar Γ))
    let C := body e Z Γ σ (seven e) (hvar Γ)
    Route (fun t => R P [] t (sort e)) Z.length A (arr Y Y) ∧
    Red A X ∧ Crossing P e Y C X V ∧ NF W ∧
    CanType P (Γ ++ [Y, X]) W ∧
    (∀ {T}, Red V T → ¬ Recover P (Γ ++ [Y, T]) W) ∧
    ¬ Recover P (Γ ++ [Y]) (wrap e (useAt Z Γ σ (ident Y)))

theorem exactStep (r : Rules P e) (w : Failure P e lo) : Exact P e lo := by
  obtain ⟨Z, Γ, σ, z, d, l, g, x, f, n, y, _, _, _, i, c, _, b, nm, _, _, u⟩ := w
  let E := seven e
  let C := body e Z Γ σ E (hvar Γ)
  have route₀ := route r z x (sevenNF e)
  have yes : SomeSort P [old Z E] C := by
    obtain ⟨_, h⟩ := c.before
    obtain ⟨_, j⟩ := codomain h
    exact ⟨_, _, .refl, j⟩
  have no : ¬ SomeSort P [arr (prod Z E) (prod Z E)] C := by
    rintro ⟨_, _, k, a⟩
    exact c.no k _ a
  obtain ⟨X, V, k, p, a, h, j, good, bad⟩ :=
    route₀.boundary (G := fun t => SomeSort P [t] C) yes no
  have t := (restored r z x d.supply a p).mp good
  have oldC := restore r z x d.supply a p t
  have loss : Lost P [V] C := SingleChange.lost bad
  have vp : Lost P [] (pi V C) := loseProduct j.first loss
  have ac := reapply r a oldC (h.one.red.trans j.red) i
  have m : Crossing P e (prod Z E) C X V :=
    ⟨n, y, a, h, ⟨k, j⟩, oldC, .prod a oldC (r.rule _), loss, vp,
      SingleChange.lostRed vp (Par.pi h.parallel (.id C)).triangle.red,
      ac, b, SingleChange.lostRed b
        (Par.beta (A := X) (.id C) (.id (ident (prod Z E)))).triangle.red⟩
  obtain ⟨_, s, q⟩ := t
  cases nm.frozen s
  refine ⟨_, _, _, X, V, z, d, l, g, x, f, route₀, p, m, nm, q, ?_, u⟩
  intro T t w
  have i := restore r z x d.supply (j.all t) (p.trans (h.one.red.trans t)) w
  exact loseLater j.first loss t .refl _ i

theorem Exact.notEP (w : Exact P e lo) : ¬ EP P := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, c, _⟩ := w
  exact c.notEP

theorem exactUniversal (lo : Nat) :
    (¬ ∀ (I : Type u) (Q : Spec I), EP Q) ↔ Exact system none lo :=
  ⟨fun h => exactStep NormalTelescope.rules ((universal lo).mp h),
    fun d h => d.notEP (NormalTelescope.systemEP h)⟩

theorem exactSingle (lo : Nat) : (¬ EP Delay.P) ↔ Exact Delay.P () lo :=
  ⟨fun h => exactStep NormalTelescope.starRules ((single lo).mp h), Exact.notEP⟩

/-- No open hypotheses, supply, prescribed codomain, or arbitrary
    iteration in either of these two tests. -/
def OnCall (P : Spec S) (e : S) :=
  ∀ {n X Y C}, R P [] Y (sort e) → NF Y →
    Route (fun a => R P [] a (sort e)) n X (arr Y Y) →
    R P [] (app (lam X C) (ident Y)) (sort e) →
    SomeSort P [] (dev (app (lam X C) (ident Y)))

def OnProduct (P : Spec S) (e : S) :=
  ∀ {n X Y C}, R P [] Y (sort e) → NF Y →
    Route (fun a => R P [] a (sort e)) n X (arr Y Y) →
    R P [] (pi X C) (sort e) → SomeSort P [] (dev (pi X C))

theorem firstDev (ep : EP P) (d : R P [] m (sort e)) : SomeSort P [] (dev m) := by
  have j := Subject.reduction (Subject.sound d) (Par.id m).triangle.red
  exact ⟨_, _, .refl, Repair.exactSort (Repair.drop (ep _ _ _ j))⟩

theorem Exact.neither (v : Exact P e lo) : ¬ (OnCall P e ∨ OnProduct P e) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, w, _⟩ := v
  obtain ⟨_, h⟩ := w.rest
  have a := Route.step (F := fun a => R P [] a (sort e)) w.first w.step h
  rintro (f | f)
  · obtain ⟨_, _, k, u⟩ := f w.domain w.normal a w.typed
    exact w.callLoss k _ u
  · obtain ⟨_, _, k, u⟩ := f w.domain w.normal a w.product
    exact w.developed k _ u

theorem testsUniversal :
    ((∀ (I : Type u) (Q : Spec I), EP Q) ↔ OnCall system none) ∧
    ((∀ (I : Type u) (Q : Spec I), EP Q) ↔ OnProduct system none) := by
  constructor
  · exact ⟨fun ep {_ _ _ _} _ _ _ d => firstDev (NormalTelescope.systemEP ep) d,
      fun f => Classical.byContradiction fun h => ((exactUniversal 0).mp h).neither (.inl f)⟩
  · exact ⟨fun ep {_ _ _ _} _ _ _ d => firstDev (NormalTelescope.systemEP ep) d,
      fun f => Classical.byContradiction fun h => ((exactUniversal 0).mp h).neither (.inr f)⟩

theorem testsSingle :
    (EP Delay.P ↔ OnCall Delay.P ()) ∧ (EP Delay.P ↔ OnProduct Delay.P ()) := by
  constructor
  · exact ⟨fun ep {_ _ _ _} _ _ _ d => firstDev ep d,
      fun f => Classical.byContradiction fun h => ((exactSingle 0).mp h).neither (.inl f)⟩
  · exact ⟨fun ep {_ _ _ _} _ _ _ d => firstDev ep d,
      fun f => Classical.byContradiction fun h => ((exactSingle 0).mp h).neither (.inr f)⟩

end FrontierResearch.ActualIdentity
