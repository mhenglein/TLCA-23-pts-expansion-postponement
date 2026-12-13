import FrontierResearch.Certify

namespace FrontierResearch.LoopTest
open Loop Tm Decoration Marks Jump
open Delay (P)
variable {X Z T m : Term} {Γ : List Term} {d : Raw Unit}

/-- A type convertible to some stage, also under the extra binders
    encountered on our way into the stored branch. -/
def Live (X : Term) :=
  ∃ c h ρ, Left c ∧ Right h ∧ Conv X ((call c h).ren ρ)

theorem liveSeed : Live seed :=
  ⟨lemmaH, proofH, id, left, right, by rw [Spines.renId]; exact .red .refl⟩

theorem Live.renames (g : Live X) (σ : Nat → Nat) : Live (X.ren σ) := by
  obtain ⟨c,h,ρ,u,v,r⟩ := g
  exact ⟨c,h,_,u,v,by simpa only [ren_ren] using Spines.convRen r σ⟩

theorem Live.change (g : Live X) (r : Conv X Z) : Live Z := by
  obtain ⟨c,h,ρ,u,v,q⟩ := g
  exact ⟨c,h,ρ,u,v,r.symm.trans q⟩

private theorem rigid (r : Red (var 0) Z) : Z = var 0 := by
  exact r.preserve (Q := fun t => t = var 0) (by
    intro a b e p; subst a; cases p; rfl) rfl

/-- After any conversion, there is a reduct with the next identity
    still visible. Neither its variable head nor its body can change. -/
theorem expose (g : Live X) :
    ∃ A Y, Red X (pi A (app (var 0) (lam Y (var 0)))) ∧ Live Y := by
  obtain ⟨c,h,ρ,u,v,r⟩ := g
  let k := call (step c) (plus h)
  have w : Live (k.ren ρ) :=
    ⟨step c, plus h, ρ, nextLeft u, nextRight v, .red .refl⟩
  obtain ⟨_, a, b⟩ := (r.trans (.red ((unfoldCall u v).ren ρ))).join
  change Red (pi _ (app (var 0) (lam ((k.ren Nat.succ).ren (under ρ)) (var 0)))) _ at b
  obtain ⟨A, B, rfl, _, hb⟩ := b.pi_inv
  obtain ⟨_, _, e, f, p⟩ := Root.fromApp hb
  cases rigid e
  rcases p with rfl | ⟨_, _, q, _⟩
  · obtain ⟨Y, _, rfl, t, z⟩ := Root.fromLam f
    cases rigid z
    have l := w.renames Nat.succ
    rw [ren_ren] at t l
    exact ⟨A, Y, a, l.change (.red t)⟩
  · cases q

inductive Layer : Term → Prop
  | product {A X : Term} : Live X → Layer (pi A (app (var 0) (lam X (var 0))))
  | applied {X : Term} : Live X → Layer (app (var 0) (lam X (var 0)))
  | identity {X : Term} : Live X → Layer (lam X (var 0))

def Active (d : Raw Unit) : Prop := ∃ Γ m T, Tag P Γ m T d ∧ Layer m

theorem progress (g : Tag P Γ m T d) (l : Layer m) :
    ∃ z, Down P z d ∧ Active z := by
  induction g with
  | atom | srt => cases l
  | prod _ b =>
    cases l with
    | product w => exact ⟨_, .cod, _, _, _, b, .applied w⟩
  | app _ a =>
    cases l with
    | applied w => exact ⟨_, .arg, _, _, _, a, .identity w⟩
  | abs a b e r =>
    cases l with
    | identity w =>
      cases Uniqueness.view (forget b) with
      | varAt j k =>
        cases j
        obtain ⟨_, _, p, y⟩ := expose ((w.renames Nat.succ).change k)
        obtain ⟨z, q, f⟩ := follow e p
        exact ⟨z, .stored a b e r p q f, _, _, _, f, .product y⟩
  | conv _ _ _ i => exact i l

theorem inaccessible (a : Active d) : ¬ Acc (Down P) d := by
  intro h
  induction h with
  | intro _ _ ih =>
    obtain ⟨_, _, _, g, l⟩ := a
    obtain ⟨z, e, b⟩ := progress g l
    exact ih z e b

def subject := lam seed (var 0)
def target := arr seed seed

theorem direct : R P [] subject target :=
  .abs (s := ()) (.start Certify.typed)
    (.prod Certify.typed (.wk Certify.typed Certify.typed) trivial)

theorem allChoices (g : Tag P Γ subject T d) : ¬ Acc (Down P) d :=
  inaccessible ⟨_, _, _, g, .identity liveSeed⟩

theorem obstruction : Final P [] subject target ∧ ¬ Covered P := by
  refine ⟨.inl direct, ?_⟩
  intro c
  obtain ⟨_, g, a⟩ := c (Subject.sound direct)
  exact allChoices g a

end FrontierResearch.LoopTest
