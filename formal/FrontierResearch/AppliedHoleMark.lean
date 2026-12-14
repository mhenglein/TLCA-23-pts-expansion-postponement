import FrontierResearch.AppliedHoleTyping

namespace FrontierResearch.AppliedHole
open Tm Regular
open ContextStep (sh)
open Loop (Term s)
open Delay (P)
variable {Γ : List Term} {A B f b a d m n r u v : Term} {σ : Nat → Term} {ρ : Nat → Nat}
  {i j : Nat}

variable {o : Term}

open MarkedStop (mark)

def result (i : Nat) (o : Term) := app (var (i+1)) (app (var 0) (sh o))
def family (i : Nat) (o : Term) := pi arrow (result i o)

theorem resultInst (b o : Term) (i : Nat) :
    (result i o).inst b = app (var i) (app b o) := by
  change app (var i) (app b ((sh o).inst b)) = _
  rw [sh, inst_ren_succ]

theorem familySub (h : σ i = var j) (o : Term) :
    (family i o).sub σ = family j (o.sub σ) := by
  simp only [family, result, sub, lift, h, ren, sh, sub_ren_succ]
  rfl

theorem familyRen (i : Nat) (o : Term) (ρ : Nat → Nat) :
    (family i o).ren ρ = family (ρ i) (o.ren ρ) := by
  rw [ren_as_sub, familySub (σ := fun n => var (ρ n)) (i := i) (j := ρ i) rfl, ← ren_as_sub]

def fill : Nat → Term
  | 0 => lam s (var 1)
  | i+1 => var (i+1)

theorem fillInst (m b o : Term) :
    (m.sub fill).inst (app b o) = m.inst (constant o b) := by
  rw [inst, inst, sub_sub]
  apply congrArg (fun f => m.sub f)
  funext i
  cases i <;> rfl

theorem fillMark (u : Conv B (result i o)) : Red (B.sub fill) (mark i) := by
  have x := convSub u fill
  have r : Red ((result i o).sub fill) (mark i) := .app .refl .beta
  have b : BareResult.Bare (mark (S := Unit) i) := .app .var .var
  exact b.down (x.trans (.red r))

theorem constantD (w : good Γ b) (h : D P Γ o s) : good Γ (constant o b) := by
  have y : D P Γ (app b o) s := .app (B := s) w h
  have x : D P Γ s s := (valid h).sorts trivial
  exact .abs (s := ()) (.wk y x) (.prod x (.wk x x) trivial)

theorem initial (h : good Γ b) (o : Term) :
    Trim (good Γ) o (B.inst b) (B.inst (constant o b)) :=
  (Trim.same _).inst (.wrap h)

theorem altered (d : D P Γ (pi A B) s) (h : good Γ b) (r : D P Γ o s)
    (v : Conv A arrow) : D P Γ (B.inst (constant o b)) s := by
  obtain ⟨_, a⟩ := domain d
  obtain ⟨_, y⟩ := codomain d
  exact instantiate y (.conv rfl (constantD h r) a v.symm)

end FrontierResearch.AppliedHole
