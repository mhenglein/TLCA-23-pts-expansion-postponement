import FrontierResearch.FreshAppliedTyping

namespace FrontierResearch.FreshApplied
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p q r t : S}
  {A B T f b c a d m w : Tm S} {σ : Nat → Tm S} {i j k : Nat}

open BareResult (Bare)
open MarkedStop (mark)

def result (e : S) (i : Nat) := app (var (i+1)) (app (var 0) (sort e))
def family (e : S) (i : Nat) := pi (arrow e) (result e i)

theorem bare (e : S) (i : Nat) : Bare (family e i) :=
  .prod (.prod .sort .sort) (.app .var (.app .var .sort))

theorem familySub (h : σ i = var j) (e : S) : (family e i).sub σ = family e j := by
  simp only [family, result, sub, lift, h, ren]
  rfl

def fill (e : S) : Nat → Tm S
  | 0 => lam (sort e) (var 1)
  | i+1 => var (i+1)

theorem fillInst (m b : Tm S) (e : S) :
    (m.sub (fill e)).inst (app b (sort e)) = m.inst (constant e b) := by
  rw [inst, inst, sub_sub]
  apply congrArg (fun f => m.sub f)
  funext i
  cases i <;> rfl

theorem fillMark (u : Conv B (result e i)) : Red (B.sub (fill e)) (mark i) := by
  have r : Red ((result e i).sub (fill e)) (mark i) := .app .refl .beta
  have b : Bare (mark (S := S) i) := .app .var .var
  exact b.down ((convSub u (fill e)).trans (.red r))

theorem constantD (w : Fresh P e) (h : good P e Γ b) : good P e Γ (constant e b) := by
  have x := (valid h).sorts w.ax
  have y : D P Γ (app b (sort e)) (sort e) := .app (B := sort e) h x
  exact .abs (.wk y x) (.prod x (.wk x x) (w.rule _))

theorem initial (h : good P e Γ b) :
    Trim e (good P e Γ) (B.inst b) (B.inst (constant e b)) :=
  (Trim.same _).inst (.wrap h)

theorem altered (w : Fresh P e) (d : D P Γ (pi A B) (sort p)) (h : good P e Γ b)
    (v : Conv A (arrow e)) : ∃ q, D P Γ (B.inst (constant e b)) (sort q) := by
  obtain ⟨_, a⟩ := domain d
  obtain ⟨_, y⟩ := codomain d
  exact ⟨_, instantiate y (.conv rfl (constantD w h) a v.symm)⟩

theorem head (h : Red (app (var i) b) T) : ∃ c, T = app (var i) c := by
  obtain ⟨_, _, p, _, t⟩ := Root.fromApp h
  cases Bare.var.fixed p
  rcases t with u | ⟨_, _, u, _⟩
  · exact ⟨_, u⟩
  cases u

theorem restore (w : Fresh P e) (d : R P Γ T (sort p))
    (h : Trim e (good P e Γ) T (m.inst b)) (x : D P Γ (m.inst b) (sort q))
    (y : Red m (mark i)) (k : D P Γ b (sort e)) (c : Conv T (app (var i) b)) :
    R P Γ (app (var i) b) (sort p) := by
  obtain ⟨_, _, t⟩ := transfer w d h x
  obtain ⟨_, u⟩ := ProductHead.someSort t x
  have a := DependentDomain.Firm.inert (T := app (var i) b) (P := P)
    (fun r => by obtain ⟨_, e⟩ := head r; cases e)
    (fun r => by obtain ⟨_, e⟩ := head r; cases e)
  have v : MarkedStop.Ready P 0 (sort e) := (MarkedStop.End.rigid .sort (fun _ => rigid w)).ready
  exact a.retype (MarkedStop.atStop v k y u) (Subject.sound d) c.symm

end FrontierResearch.FreshApplied
