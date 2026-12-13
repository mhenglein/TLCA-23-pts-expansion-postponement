import FrontierResearch.CompatibleSubstitutions.FixedBody

namespace FrontierResearch.CompatibleSubstitutions.Dependent
open Tm Regular ContextStep ContextInput OneHead
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {D M N X Y Z J w a h : Tm S} {p q s e : S}

/-- w is under y:D,z:ΠM.N. It can use either variable. -/
def arg (w a : Tm S) := w.sub (lift (single a))
def fn (D w : Tm S) := lam D (app (var 1) w)

/-- Replay the argument and the new codomain, independently.
    Their common input need not have an R sort. -/
theorem inner (d : Plan P older (pi M N :: Γ) D (sort p))
    (b : Plan P (up older) (D :: pi M N :: Γ) w (sh (sh M)))
    (g : R P Γ a (pi X Y)) (l : Red M X) (k : Red N Y)
    (z : Conv (sh X) Z)
    (f : Plan P older (Z :: D.inst a :: Γ) (underOne Y) (sort q))
    (u : P.rule p q s) :
    R P Γ ((fn D w).inst a) (pi (D.inst a) ((underOne Y).inst (arg w a))) := by
  have i : Images P (pi M N :: Γ) Γ (single a) older := by
    refine ⟨valid g, ?_⟩
    intro j A v
    cases v with
    | zero =>
      rw [← Tm.inst, inst_ren_succ]
      exact ⟨⟨_, .pi l k, g⟩, fun e => (e rfl).elim⟩
    | succ v =>
      rw [← Tm.inst, inst_ren_succ]
      exact ⟨⟨_,.refl,(valid g).vars v⟩, fun _ => (valid g).vars v⟩
  have t : R P Γ (D.inst a) (sort p) := Repair.exactSort (replay d i).1
  obtain ⟨_, r, y⟩ := (replay b (i.extend t)).1
  rw [sub_ren_succ, ← Tm.inst, inst_ren_succ] at r
  obtain ⟨_, n, m⟩ := ((Conv.red (l.ren Nat.succ)).symm.trans (.red r)).join
  obtain ⟨_, o, v⟩ := (z.symm.trans (.red n)).join
  have j : R P (D.inst a :: Γ) (arg w a) _ := .reduce rfl y (m.trans v)
  have cod := Repair.exactSort (plug f j o)
  have a' : R P (D.inst a :: Γ) (sh a) (pi (sh X) (underOne Y)) := .wk g t
  exact .abs (.app (.reduce rfl a' (.pi (n.trans v) .refl)) j) (.prod t cod u)

theorem align (old : R P (D :: pi M N :: Γ) (app (var 1) w) J)
    (k : Red N Y) : Conv (arg J a) ((underOne Y).inst (arg w a)) := by
  obtain ⟨_, _, f, _, t⟩ := Pair.appInv old
  have p : Red (pi (sh (sh M)) (underOne (underOne N))) _ :=
    Pair.varInv f (.succ .zero)
  obtain ⟨_, _, eq, _, r⟩ := p.pi_inv
  cases eq
  have l := ((r.sub _).trans t).sub (lift (single a))
  rw [← Tm.inst, sub_inst] at l
  have cancel : (underOne (underOne N)).sub (lift (lift (single a))) = underOne N := by
    unfold underOne
    rw [sub_ren, sub_ren, ren_as_sub]
    apply congrArg (fun σ => N.sub σ)
    funext i
    cases i <;> rfl
  rw [cancel] at l
  exact (Conv.red l).symm.trans (.red ((k.ren _).sub _))

theorem sorted (r : Rules P e) (d : Plan P older (pi M N :: Γ) D (sort p))
    (b : Plan P (up older) (D :: pi M N :: Γ) w (sh (sh M)))
    (g : R P Γ a (pi X Y)) (l : Red M X) (k : Red N Y)
    (z : Conv (sh X) Z)
    (f : Plan P older (Z :: D.inst a :: Γ) (underOne Y) (sort q))
    (u : P.rule p q s)
    (old : R P (D :: pi M N :: Γ) (app (var 1) w) J)
    (h₀ : R P Γ h (checker e (pi M N) (pi D J))) :
    R P Γ (arrow e (app (app h a) ((fn D w).inst a))) (sort e) := by
  have m := inner d b g l k z f u
  have y : R P Γ (app h a) (pi (pi (D.inst a) (arg J a)) (sort e)) :=
    .app (B := pi (pi D J) (sort e)) (.reduce rfl h₀ (.pi (.pi l k) .refl)) g
  obtain ⟨_, i, t⟩ := (align (a := a) old k).join
  exact arrowSort r (.app (B := sort e) (.reduce rfl y (.pi (.pi .refl i) .refl))
    (.reduce rfl m (.pi .refl t)))

end FrontierResearch.CompatibleSubstitutions.Dependent
