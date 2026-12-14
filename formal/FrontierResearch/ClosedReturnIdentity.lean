import FrontierResearch.ClosedReturnForm

namespace FrontierResearch.ClosedReturn
open Tm Regular
open ExtraArgument.Fixed (NF NonLam)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p s t : S}
  {a b f g m n T U A B C X Y L E : Tm S}
  {σ τ θ : Nat → Tm S} {ρ : Nat → Nat} {i j r : Nat}
  {k l : Nat → Bool} {δ ε : Nat → Tm S} {ψ : Nat → Nat} {V d c : Tm S}
open NormalTelescope (Tel Supply Blocks Rules tail)
open LambdaInput (Cofinal)
open NormalTelescope (prod feed skip dummy system)
open NormalReturn (arr)

/-- One fixed normal type and a single fixed closed argument. -/
def H (e : S) : Tm S := pi (sort e) (pi (var 0) (var 1))
def identity (e : S) : Tm S := lam (sort e) (lam (var 0) (var 0))

def body (e : S) (L f a : Tm S) :=
  app (app (app (var 0) (sh (arr L (sort e)))) (sh f)) (sh a)

def test (e : S) (L f a : Tm S) :=
  app (lam (H e) (body e L f a)) (identity e)

theorem fixed (r : Rules P e) :
    NF (H e) ∧ NF (identity e) ∧ R P [] (H e) (sort e) ∧ R P [] (identity e) (H e) := by
  have s : R P [] (sort e) (sort e) := .ax r.ax
  have v : R P [sort e] (var 0) (sort e) := .start s
  have p : R P [sort e] (pi (var 0) (var 1)) (sort e) := .prod v (.wk v v) (r.rule _)
  have y : R P [] (H e) (sort e) := .prod s p (r.rule _)
  exact ⟨.pi .sort (.pi .var .var), .lam .sort (.lam .var .var), y,
    .abs (.abs (.start v) p) y⟩

theorem atType (j : R P Γ m (H e)) (u : R P Γ X (sort e)) :
    R P Γ (app m X) (arr X X) := by
  have h := Has.app (B := pi (var 0) (var 1)) j u
  exact h

theorem applyId (j : R P Γ m (H e)) (u : R P Γ X (sort e)) (v : R P Γ f X) :
    R P Γ (app (app m X) f) X := by
  have h := Has.app (B := sh X) (atType j u) v
  rwa [inst_ren_succ] at h

theorem toFixed (r : Rules P e) (h : Data P e L b a) :
    Data P e (H e) (body e L (lam L b) a) (identity e) := by
  obtain ⟨n, v, x, y⟩ := fixed r
  have i : R P [H e] (var 0) (H e) := .start x
  have j := applyId i (.wk (h.arrow r) x) (.wk h.fn x)
  rw [NormalReturn.arrRen] at j
  have w : R P [H e] (body e L (lam L b) a) (sort e) :=
    .app (B := sort e) j (.wk h.input x)
  have d : NF (arr L (sort e)) := .pi h.parts.1 .sort
  refine ⟨x, .abs w (.prod x ((valid w).sorts r.ax) (r.rule _)), y,
    .lam n (.app (.app (.app .var (d.ren _) ?_) (h.left.ren _) ?_) (h.right.ren _) ?_), v⟩
  all_goals intro _ _ eq; cases eq

theorem expose (e : S) (L f a : Tm S) :
    (body e L f a).inst (identity e) = app (app (app (identity e) (arr L (sort e))) f) a := by
  change app (app (app (identity e) ((sh _).inst _)) ((sh f).inst _)) ((sh a).inst _) = _
  rw [inst_ren_succ, inst_ren_succ, inst_ren_succ]

theorem reveal (e : S) (L f a : Tm S) : Red (test e L f a) (app f a) := by
  refine .trans .beta ?_
  rw [expose]
  exact .trans (.app (.app .beta .refl) .refl) (.app .beta .refl)


end FrontierResearch.ClosedReturn
