import CaptureBarrier

/-! A raw obstruction to every last open substitution. There are
no typing assumptions on the template, supply, or product here. -/
namespace FrontierResearch.BinderCapture
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

open ContextStep (sh)
open TwinStream (Head)
open NeutralReflect (Generated)

open NormalTelescope (Rules ClosedSpecializes dummy)
open PredicateBinder (PairData Compare after)
open SingleChange (SomeSort)
open NeutralReflect (Covered)
open HeadDelivery (Reaches Call)
open TwoActual (Six)
variable {e : S} {I L v p₀ : Tm S} {lo : Nat}

open PredicateBinder (base testTy applyTo)
open NormalReturn (arr)
variable {H E d : Tm S}

def RawCall (m : Tm S) :=
  ∃ v σ A B, v.sub σ = m ∧ Head v (pi A B) ∧ ∃ n, Red v n ∧ Made n

theorem raw (h : OpenCall P e p₀) : RawCall (app p₀ (after e)) := by
  obtain ⟨_, _, _, _, _, _, _, ⟨_, l, n⟩, j, k⟩ := h
  exact ⟨_, _, _, _, k, j, _, l, closure n⟩

theorem extract (h : RawCall (app (lam A b) a)) (n : NF a) :
    ∃ C d, Trim 0 b d ∧ ∃ v, Red (app (lam C d) a) v ∧ Made v := by
  obtain ⟨v, σ, _, _, k, j, w, l, t⟩ := h
  cases v with
  | var => cases j with | cons p => cases p
  | app g y =>
    obtain ⟨x, f⟩ := Tm.app.inj k
    cases g with
    | var => cases j with | cons p => cases p with | left u => cases u
    | lam T U =>
      obtain ⟨_, z⟩ := Tm.lam.inj x
      obtain ⟨τ, m, k, r⟩ := replace σ
      have b' := trim k U
      rw [z] at b'
      have e := l.sub τ
      have q := r y (f.symm ▸ n)
      rw [sub, q, f, sub] at e
      exact ⟨_, _, b', _, e, t.sub m⟩
    | _ => cases x
  | _ => cases k

def shell (e : S) (A H E T a : Tm S) :=
  applyTo (var 0) A (lam H (pi E (pi (observe e (var 2)) T))) a

theorem stable (h : Trim 0 (shell e A H E T a) m) :
    ∃ A' H' E' T' a', m = shell e A' H' E' T' a' := by
  obtain ⟨_, _, rfl, k, _⟩ := h.call (fun x => False.elim (x.1.1.1 rfl))
  obtain ⟨_, _, rfl, u, b⟩ := k.call (fun x => False.elim (x.1.1 rfl))
  obtain ⟨_, _, rfl, z, _⟩ := u.call (fun x => False.elim (x.1 rfl))
  obtain ⟨_, _, rfl, _, v⟩ := b.bind (fun x => False.elim (visibleArg e 2 x.2.2.1))
  obtain ⟨_, _, rfl, _, w⟩ := v.product (fun x => False.elim (visibleArg e 2 x.2.1))
  obtain ⟨_, _, rfl, y, _⟩ := w.product (fun x => False.elim (visibleArg e 2 x.1))
  rw [z.normal .var, fixedArg y]
  exact ⟨_, _, _, _, _, rfl⟩

theorem leads (r : Rules P e) (C A H E T a : Tm S) :
    ∃ D V, Head (app (lam C (shell e A H E T a)) (after e))
      (pi D (pi (observe e (after e)) V)) := by
  let z := after e
  let σ := Tm.single z
  let F := lam H (pi E (pi (observe e (var 2)) T))
  have g : Head (app (lam C (shell e A H E T a)) z) (app (F.sub σ) (a.sub σ)) :=
    .cons .root (PredicateBinder.immediate e (A.sub σ) (F.sub σ) (a.sub σ))
  have y := g.trans (.cons .root .nil)
  have d := (PredicateBinder.both r).2
  simp only [inst, sub, observeSub r, lift, σ, z, Tm.single, NormalTelescope.closedRen d,
    NormalTelescope.closed d] at y
  exact ⟨_, _, y⟩

theorem shellOutside (r : Rules P e) (C A H E T a : Tm S) :
    Outside (app (lam C (shell e A H E T a)) (after e)) := by
  obtain ⟨_, _, k⟩ := leads r C A H E T a
  apply Outside.follow (a := sort e) _ k (Made.normal .sort)
  rw [inst, sub, NormalTelescope.closed (observeSort r (PredicateBinder.both r).2)]
  exact productOutside (observeOutside e (PredicateBinder.normal e).2.1)

theorem excludes (r : Rules P e) (C A H E T a : Tm S) :
    ¬ RawCall (app (lam C (shell e A H E T a)) (after e)) := by
  intro h
  obtain ⟨_, _, t, x⟩ := extract h (PredicateBinder.normal e).2.1
  obtain ⟨_, _, _, _, _, rfl⟩ := stable t
  exact shellOutside r _ _ _ _ _ _ x

end FrontierResearch.BinderCapture
