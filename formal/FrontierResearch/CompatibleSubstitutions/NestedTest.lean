import FrontierResearch.CompatibleSubstitutions.NestedDescent

namespace FrontierResearch.CompatibleSubstitutions.Nested.Check
open Tm Regular ContextStep OneHead Erasing
open Universal (Ω)
open ContextForce (rules)

def A := erase e
def c : Term := var 0
def T := app (lam e c) c
def Γ := [e]
def Δ := H none (sh T) :: G none A c :: Γ
def inner := tag none (call c)
def outerT := app (lam e (sh inner)) e

theorem lower : Layer Ω none Γ A c c T := by
  have z : R Ω [] e e := .ax trivial
  have s : R Ω Γ e e := .wk z z
  have a : R Ω Γ A e := .wk (accept z) z
  have b : R Ω (A :: Γ) c e := .reduce rfl (.start a) (erases e).red
  have u : R Ω Γ (pi A c) e := .prod a b trivial
  have y : R Ω Γ c e := .start z
  have f : R Ω Γ (lam e c) (pi e e) :=
    .abs (.start s) (.prod (u := none) s (.wk s s) trivial)
  refine ⟨formG rules u b, .app (B := e) f y, ⟨_, (erases e).red,y⟩,
    .beta (b := c), ?_⟩
  intro l
  have j := BareResult.Bare.fixed (BareResult.Bare.var (i := 0)) l
  cases j

theorem bottom : BelowArrow Ω Γ none (c.inst c) :=
  close rules lower (.inl ⟨_,.refl,.var⟩)

theorem inside : R Ω Δ inner e := lower.build rules bottom

theorem upper : Layer Ω none Δ e (sh inner) e outerT := by
  have z : R Ω Δ e e := (valid inside).sorts trivial
  have b := Has.wk inside z
  have u : R Ω Δ (pi e (sh inner)) e := .prod z b trivial
  have f : R Ω Δ (lam e (sh inner)) (pi e e) :=
    .abs b (.prod (u := none) z (.wk z z) trivial)
  refine ⟨formG rules u b, .app (B := e) f z, ⟨_, .refl,z⟩, ?_, ?_⟩
  · rw [inst_ren_succ]
    have p := One.beta (A := e) (b := sh (sh inner)) (a := e)
    rw [inst_ren_succ] at p
    simpa only [outerT, e, sh, ren, ren_ren, under] using p
  · rw [inst_ren_succ]
    intro l
    obtain ⟨_,_,eq,_,_⟩ := ContextForce.rigid l
    cases eq

theorem step : Next Ω none Δ ((sh inner).inst e) Γ (c.inst c) := by
  rw [inst_ren_succ]
  exact .peel lower .refl

theorem twice :
    (¬ R Ω (G none A c :: Γ) (call c) (arrow none (sh T))) ∧
    (¬ R Ω (G none e (sh inner) :: Δ) (call e) (arrow none (sh outerT))) ∧
    R Ω (H none (sh outerT) :: G none e (sh inner) :: Δ) (tag none (call e)) e ∧
    Goal Ω (G none e (sh inner) :: Δ) none (sh outerT) (call e) := by
  have h := back rules step bottom
  exact ⟨lower.lost, upper.lost, upper.build rules h, (upper.iff rules).mpr h⟩

end FrontierResearch.CompatibleSubstitutions.Nested.Check
