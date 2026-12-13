import FrontierResearch.Decoration

namespace FrontierResearch.MarkedEP
open Tm Regular Uniqueness Repair Decoration Marks
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {m A T U : Tm S} {x : Raw S}

/-- Only one accessible decoration is required for each ordinary derivation. -/
def Covered (P : Spec S) : Prop :=
  ∀ {Γ m T}, D P Γ m T → ∃ x, Tag P Γ m T x ∧ SN x

private def Done (P : Spec S) (x : Raw S) : Prop :=
  ∀ {Γ m T}, Tag P Γ m T x → Valid P .only Γ → Infer P Γ m T

private theorem close (k : R P Γ m U) (c : Conv U T) : Infer P Γ m T := by
  obtain ⟨_, p, q⟩ := c.join
  exact ⟨_, q, .reduce rfl k p⟩

/-- The inner induction uses only its conversion case. Every other
    recursive call uses a strict subterm of the decorated subject. -/
private theorem one (h : Tag P Γ m T x)
    (sub : ∀ y z, Inside y x → Steps y z → Done P z) (v : Valid P .only Γ) :
    Infer P Γ m T := by
  induction h with
  | atom d =>
    cases view d with
    | varAt l c => exact close (v.vars l) c
  | srt d =>
    cases view d with
    | ax a c => exact close (v.sorts a) c
  | prod a b r =>
    have ha := exactSort (sub _ _ (.part .dom) .refl a v)
    have hb := exactSort (sub _ _ (.part .cod) .refl b (v.extend ha))
    exact ⟨_, .refl, .prod ha hb r⟩
  | abs a b e r =>
    have ha := exactSort (sub _ _ (.part .ann) .refl a v)
    have w := v.extend ha
    obtain ⟨C, p, hb⟩ := sub _ _ (.more (.more (.part .arg) .fn) .body) .refl b w
    -- The codomain can be larger than the body. Its entire decorated
    -- proof is retained to the right of keep, under the same binder.
    obtain ⟨_, q, d⟩ := follow e p
    have hc := exactSort (sub _ _ (.more (.part .arg) .body) q d w)
    exact ⟨_, .pi .refl p, .abs hb (.prod ha hc r)⟩
  | @app Γ f a _ _ _ _ g d =>
    obtain ⟨_, p, hf⟩ := sub _ _ (.part .fn) .refl g v
    obtain ⟨_, _, rfl, u, e⟩ := p.pi_inv
    obtain ⟨_, q, ha⟩ := sub _ _ (.part .arg) .refl d v
    obtain ⟨_, l, n⟩ := Conv.join (.trans (.symm (.red u)) (.red q))
    exact ⟨_, e.sub (single a), .app (.reduce rfl hf (.pi l .refl)) (.reduce rfl ha n)⟩
  | conv _ _ c i =>
    obtain ⟨_, p, k⟩ := i sub v
    exact close k ((Conv.red p).symm.trans c)

theorem infer (h : Tag P Γ m T x) (sn : SN x) (v : Valid P .only Γ) : Infer P Γ m T :=
  descend (Q := Done P) sn (fun _ sub _ _ _ g w => one g sub w) h v

private theorem last (d : D P (A :: Γ) m T) : ∃ s, D P Γ A (sort s) := by
  generalize e : A :: Γ = Δ at d
  induction d with
  | ax => cases e
  | start a | wk _ a => cases e; exact ⟨_, a⟩
  | prod _ _ _ i _ | app _ _ i _ | conv _ _ _ _ i _ | reduce _ _ _ i => exact i e
  | abs _ _ _ i => exact i e

private theorem context (c : Covered P) (d : D P Γ m T) : Valid P .only Γ := by
  induction Γ generalizing m T with
  | nil => exact ⟨fun a => .ax a, fun l => by cases l⟩
  | cons A Γ ih =>
    obtain ⟨_, g⟩ := last d
    have v := ih g
    obtain ⟨_, k, n⟩ := c g
    exact v.extend (exactSort (infer k n v))

theorem ofCovered (c : Covered P) : EP P := by
  apply finish
  intro Γ m T d
  obtain ⟨_, k, n⟩ := c d
  exact infer k n (context c d)

/-- Normalization of the specifically decorated subjects suffices. -/
theorem postponement (sn : ∀ {Γ m T x}, Tag P Γ m T x → SN x) : EP P := by
  apply ofCovered
  intro Γ m T d
  obtain ⟨x, h⟩ := decorate d
  exact ⟨x, h, sn h⟩

end FrontierResearch.MarkedEP
