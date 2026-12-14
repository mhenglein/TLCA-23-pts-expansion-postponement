import FrontierResearch.ResidualCallPath

namespace FrontierResearch.ResidualCall
open Tm Regular
open NormalTelescope (prod)
open Uniqueness (view)
open DependentRead (Event)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {p : S} {A B C L X T U : Tm S}
  {u a b c d f g m n r x : Tm S} {i : Nat} {H : Source S}

/-- Extend the list of local binders at its outer end. -/
def Source.over (H : Source S) (Γ : List (Tm S)) := { H with ctx := H.ctx ++ Γ }

def Source.full (H : Source S) : Source S :=
  ⟨H.ctx.map dev, dev H.ann, dev H.body, dev H.arg⟩

theorem Source.overOver (H : Source S) (A : Tm S) (Γ : List (Tm S)) :
    (H.over [A]).over Γ = H.over (A :: Γ) := by
  simp [over]

theorem Source.fullOver (H : Source S) (A : Tm S) :
    (H.over [A]).full = H.full.over [dev A] := by
  simp [over, full]

inductive Site : Source S → Tm S → Tm S → Prop
  | root {A b a : _} : Site ⟨[], A, b, a⟩ (app (lam A b) a) (b.inst a)
  | fn {H f g a : _} : Site H f g → Site H (app f a) (app g a)
  | arg {H f a b : _} : Site H a b → Site H (app f a) (app f b)
  | ann {H L X b : _} : Site H L X → Site H (lam L b) (lam X b)
  | body {H L b c : _} : Site H b c → Site (H.over [L]) (lam L b) (lam L c)
  | dom {H L X B : _} : Site H L X → Site H (pi L B) (pi X B)
  | cod {H L B C : _} : Site H B C → Site (H.over [L]) (pi L B) (pi L C)

theorem Site.event (r : Site H m n) : Event H.ann m n := by
  induction r with
  | root => exact .root
  | fn _ i => exact .fn i
  | arg _ i => exact .arg i
  | ann _ i => exact .ann i
  | body _ i => exact .body i
  | dom _ i => exact .dom i
  | cod _ i => exact .cod i

theorem Site.typed (r : Site H m n) (x : D P Γ m T) : ∃ U, D P (H.ctx ++ Γ) H.term U := by
  induction r generalizing Γ T with
  | root => exact ⟨_, x⟩
  | fn _ i => cases view x with | app f _ _ => exact i f
  | arg _ i => cases view x with | app _ a _ => exact i a
  | ann _ i =>
    cases view x with
    | abs _ p _ => obtain ⟨_, d⟩ := domain p; exact i d
  | body _ i =>
    cases view x with
    | abs u _ _ => simpa only [Source.over, Source.term, List.append_assoc, List.cons_append,
        List.nil_append] using i u
  | dom _ i => cases view x with | prod a _ _ _ => exact i a
  | cod _ i =>
    cases view x with
    | prod _ u _ _ => simpa only [Source.over, Source.term, List.append_assoc, List.cons_append,
        List.nil_append] using i u

theorem Site.mark (r : Site H m n) (x : D P Γ m T) : Mark P (H.over Γ) Γ m n := by
  induction r generalizing Γ T with
  | root => exact .beta (.start (valid x)) (.id _) (.id _)
  | fn _ i => cases view x with | app f _ _ => exact .app (i f) (.id _)
  | arg _ i => cases view x with | app _ a _ => exact .app (.id _) (i a)
  | ann _ i =>
    cases view x with
    | abs _ p _ => obtain ⟨_, d⟩ := domain p; exact .lam (i d) (.id _)
  | body _ i =>
    rw [Source.overOver]
    cases view x with | abs u _ _ => exact .lam (.id _) (i u)
  | dom _ i => cases view x with | prod a _ _ _ => exact .pi (i a) (.id _)
  | cod _ i =>
    rw [Source.overOver]
    cases view x with | prod _ u _ _ => exact .pi (.id _) (i u)

end FrontierResearch.ResidualCall
