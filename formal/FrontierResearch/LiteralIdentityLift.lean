import FrontierResearch.LiteralIdentityImage

namespace FrontierResearch.LiteralIdentity
open Tm Regular Uniqueness
open ExtraArgument.Fixed (NF NonLam)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q : S}
  {a m n f g A B T U b v : Tm S} {i : Nat}

variable {k : Marks}

/-- The one exclusion needed for lifting. An erased call cannot have
    been the function of a larger application. -/
theorem notFunction (t : Typed e Γ k) (y : k i = true)
    (d : D P Γ (app (var i) a) (pi A B)) : False := by
  cases view d with
  | app h _ c =>
    cases view h with
    | varAt w z =>
      have u := lookupEq w (t y)
      subst_vars
      have bad : Conv (sort e) (pi A B) := (convSub (piParts z).2 (single a)).trans c
      obtain ⟨_, l, r⟩ := bad.join
      obtain ⟨_, _, rfl, _⟩ := r.pi_inv
      cases l.fromSort

theorem Image.pull (t : Typed e Γ k) (d : D P Γ m T)
    (r : Image e k m n) (w : Par n v) : ∃ U, Par m U ∧ Image e k U v := by
  induction r generalizing Γ T v with
  | keep y => cases w; exact ⟨_, .var, .keep y⟩
  | mark y =>
    cases (NF.lam NF.sort NF.var).frozen w.red
    exact ⟨_, .var, .mark y⟩
  | sort => cases w; exact ⟨_, .sort, .sort⟩
  | pi _ _ i j =>
    cases view d with
    | prod x y _ _ =>
      cases w with
      | pi l h =>
        obtain ⟨_, p', b'⟩ := i t x l
        obtain ⟨_, u, z⟩ := j t.next y h
        exact ⟨_, .pi p' u, .pi b' z⟩
  | lam _ _ i j =>
    cases view d with
    | abs y g _ =>
      obtain ⟨_, x⟩ := domain g
      cases w with
      | lam l h =>
        obtain ⟨_, p', b'⟩ := i t x l
        obtain ⟨_, u, z⟩ := j t.next y h
        exact ⟨_, .lam p' u, .lam b' z⟩
  | skip y _ i =>
    cases view d with
    | app _ x _ =>
      obtain ⟨_, p', b'⟩ := i t x w
      exact ⟨_, .app .var p', .skip y b'⟩
  | app r _ i j =>
    cases view d with
    | app x y _ =>
      cases w with
      | app l h =>
        obtain ⟨_, p', b'⟩ := i t x l
        obtain ⟨_, u, z⟩ := j t y h
        exact ⟨_, .app p' u, .app b' z⟩
      | beta l h =>
        obtain ⟨_, u, z⟩ := j t y h
        cases r with
        | mark g =>
          cases l
          exact ⟨_, .app .var u, .skip g z⟩
        | skip g _ => exact False.elim (notFunction t g x)
        | lam =>
          obtain ⟨_, p', b'⟩ := i t x (.lam (.id _) l)
          cases p' with
          | lam _ p'' =>
            cases b' with
            | lam _ tag => exact ⟨_, .beta p'' u, tag.inst z⟩

theorem Image.liftRed (t : Typed e Γ k) (d : D P Γ m T)
    (r : Image e k m n) (w : Red n v) : ∃ U, Red m U ∧ Image e k U v := by
  apply w.preserve (Q := fun u => ∃ U, Red m U ∧ Image e k U u) _ ⟨_, .refl, r⟩
  rintro _ _ ⟨_, h, s⟩ p'
  obtain ⟨_, q', z⟩ := s.pull t (Subject.reduction d h) p'
  exact ⟨_, h.trans q'.red, z⟩

end FrontierResearch.LiteralIdentity
