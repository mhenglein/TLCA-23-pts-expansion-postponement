import NeutralExtend

/-! Raw syntax from normal templates. The supplied values need no typing.
The two constructors allow branching applications and nested substitutions. -/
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

inductive Made : Tm S → Prop where
  | put {m : Tm S} {σ : Nat → Tm S} :
      NF m → (∀ i, Made (σ i)) → Made (m.sub σ)
  | app {f a : Tm S} : Made f → Made a → Made (Tm.app f a)
  | var (i : Nat) : Made (var i)

theorem Made.normal (n : NF m) : Made m := by
  have j := Made.put n Made.var
  rwa [sub_id] at j

theorem Made.ren (h : Made m) (ρ : Nat → Nat) : Made (m.ren ρ) := by
  induction h with
  | put n _ ih => rw [ren_sub]; exact .put n ih
  | app _ _ i j => exact .app i j
  | var => exact .var _

theorem Made.old (u : ∀ i, Made (σ i)) : ∀ i, Made (lift σ i) := by
  rintro (_ | i)
  · exact .var _
  · exact (u i).ren _

theorem Made.sub (h : Made m) (u : ∀ i, Made (σ i)) : Made (m.sub σ) := by
  induction h with
  | put n _ ih => rw [sub_sub]; exact .put n ih
  | app _ _ i j => exact .app i j
  | var => exact u _

theorem Made.plug (h : Made b) (u : Made a) : Made (b.inst a) := by
  apply h.sub
  rintro (_ | i)
  · exact u
  · exact .var _

theorem Made.parts (h : Made (Tm.app f a)) : Made f ∧ Made a := by
  generalize r : Tm.app f a = m at h
  induction h with
  | put n u ih =>
    cases n with
    | var => exact ih _ r
    | app x y _ =>
      cases r
      exact ⟨.put x u, .put y u⟩
    | _ => cases r
  | app x y => cases r; exact ⟨x, y⟩
  | var => cases r

theorem Made.lam (h : Made (Tm.lam A b)) :
    ∃ C d σ, NF C ∧ NF d ∧ (∀ i, Made (σ i)) ∧ A = C.sub σ ∧ b = d.sub (lift σ) := by
  generalize r : Tm.lam A b = m at h
  induction h with
  | put n u ih =>
    cases n with
    | var => exact ih _ r
    | lam x y =>
      cases r
      exact ⟨_, _, _, x, y, u, rfl, rfl⟩
    | _ => cases r
  | _ => cases r

theorem Made.pi (h : Made (Tm.pi A b)) :
    ∃ C d σ, NF C ∧ NF d ∧ (∀ i, Made (σ i)) ∧ A = C.sub σ ∧ b = d.sub (lift σ) := by
  generalize r : Tm.pi A b = m at h
  induction h with
  | put n u ih =>
    cases n with
    | var => exact ih _ r
    | pi x y =>
      cases r
      exact ⟨_, _, _, x, y, u, rfl, rfl⟩
    | _ => cases r
  | _ => cases r

theorem Made.step (h : Made m) (d : WeakHead.Step m n) : Made n := by
  induction d with
  | root =>
    obtain ⟨p, y⟩ := h.parts
    obtain ⟨_, _, _, _, v, u, _, rfl⟩ := p.lam
    exact (Made.put v (Made.old u)).plug y
  | left _ i => exact .app (i h.parts.1) h.parts.2

theorem Made.head (h : Made m) (d : Head m n) : Made n := by
  induction d with
  | nil => exact h
  | cons p _ i => exact i (h.step p)

theorem Made.follow (h : Made m) (d : Head m (Tm.pi A B)) (u : Made a) : Made (B.inst a) := by
  obtain ⟨_, _, _, _, v, j, _, rfl⟩ := (h.head d).pi
  exact (Made.put v (Made.old j)).plug u

theorem spine (h : PrincipalSupply.Spine P Γ f T) (v : ∀ {i X}, Lookup Γ i X →
    VisibleArgument.AtHead i f → Made X) : Made T := by
  induction h with
  | start k => exact v k .var
  | next _ d n _ i => exact (i (fun l x => v l (.app x))).follow d (.normal n)

theorem generated (h : Generated P Γ m) : ∃ n, Red m n ∧ Made n := by
  obtain ⟨Y, _, _, T, n, _, x, d, l⟩ := h
  have t : Made T := by
    apply spine d
    intro i A k y
    have eq : i = 0 := by
      clear d
      induction x with
      | var => cases y; rfl
      | app _ z => cases y with | app p => exact z p
    subst i
    cases k
    exact (Made.normal n).ren _
  have p := l.ren Nat.pred
  rw [Thin.lower] at p
  exact ⟨_, p, t.ren _⟩

end FrontierResearch.BinderCapture
