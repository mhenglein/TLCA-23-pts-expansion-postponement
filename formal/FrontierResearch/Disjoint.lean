import FrontierResearch.Diagonal

/-! An exit supplied by an open call and one supplied by instantiating
    its type cannot be at the same head. -/
namespace FrontierResearch.Disjoint
open Tm Regular Saturation SpineDepth Diagonal
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {T U V m : Tm S}
  {w z : List Dir} {E F : Mask} {i j : Nat}

def clearMarks : List Dir → List Dir
  | [] => []
  | .dom :: w => .dom :: clearMarks w
  | .cod _ :: w => .cod False :: clearMarks w

private theorem singleHead (h : AtHead i m) (g : AtHead j m) : i = j := by
  induction h with
  | var => cases g; rfl
  | app _ ih => cases g with | app p => exact ih p

/-- The first check may stop only at indices in E. The second may stop
    at indices in F but does not enable any later binders. -/
theorem meet (a : Seen E w m) (b : Seen F (clearMarks w) m)
    (sep : ∀ i, E i → F i → False) : Whole w m := by
  induction a generalizing F with
  | nil => exact .nil
  | dom _ ih =>
    rw [clearMarks] at b
    cases b with
    | dom g => exact .dom (ih g sep)
    | hit _ h => cases h
  | cod _ ih =>
    rw [clearMarks] at b
    cases b with
    | cod g =>
      apply Whole.cod (ih g ?_)
      intro i
      cases i with
      | zero => exact fun _ h => h.elim
      | succ => exact sep _
    | hit _ h => cases h
  | @hit _ w i _ e h =>
    cases w with
    | nil => exact .nil
    | cons d w =>
      cases d <;> rw [clearMarks] at b
      · cases b with
        | dom => cases h
        | hit k g => cases singleHead h g; exact (sep i e k).elim
      · cases b with
        | cod => cases h
        | hit k g => cases singleHead h g; exact (sep i e k).elim

def Full (w : List Dir) (T : Tm S) : Prop := ∃ U, Red T U ∧ Whole w U

private theorem asSeen (h : Whole w T) : Seen E w T := by
  induction h generalizing E with
  | nil => exact .nil
  | dom _ i => exact .dom i
  | cod _ i => exact .cod i

private theorem unmark (h : Whole w T) : Whole (clearMarks w) T := by
  induction h with
  | nil => exact .nil
  | dom _ i => exact .dom i
  | cod _ i => exact .cod i

theorem Full.possible (h : Full w T) : Can empty w T := by
  obtain ⟨_, r, v⟩ := h
  exact ⟨_, r, asSeen v⟩

theorem Full.conv (h : Full w T) (c : Conv T U) : Full w U := by
  obtain ⟨_, p, x⟩ := h
  obtain ⟨_, q, r⟩ := Conv.join (c.symm.trans (.red p))
  exact ⟨_, q, meet ((asSeen (E := empty) x).red r)
    ((asSeen (E := empty) (unmark x)).red r) (fun _ h => h.elim)⟩

theorem Full.sub (h : Full w T) (σ : Nat → Tm S) : Full w (T.sub σ) := by
  obtain ⟨_, p, x⟩ := h
  refine ⟨_, p.sub σ, ?_⟩
  clear p
  induction x generalizing σ with
  | nil => exact .nil
  | dom _ i => exact .dom (i σ)
  | cod _ i => exact .cod (i _)

theorem Full.ren (h : Full w T) (ρ : Nat → Nat) : Full w (T.ren ρ) := by
  rw [ren_as_sub]; exact h.sub _

/-- Meet after joining the two reducts. There is no bound on reduction
    and the simultaneous substitution need not be well typed. -/
theorem fullOfInstance {σ : Nat → Tm S} (a : Can empty w T) (b : Full w (T.sub σ)) :
    Full w T := by
  obtain ⟨_, p, x⟩ := a
  obtain ⟨_, q, y⟩ := b
  obtain ⟨_, r, v⟩ := readFree (σ := σ) (m := T) (w := clearMarks w)
    ⟨_, q, asSeen (unmark y)⟩
  obtain ⟨_, s, t⟩ := Conv.join ((Conv.red p).symm.trans (.red r))
  exact ⟨_, p.trans s, meet (x.red s) (v.red t) (fun _ h => h.elim)⟩

/-- The domain at the far end may be instantiated and converted. The
    intermediate products on the path may themselves need conversion. -/
inductive Contains : Tm S → List Dir → Tm S → Prop
  | leaf {V : Tm S} (τ : Nat → Tm S) : Contains (V.sub τ) [] V
  | dom {A B V : Tm S} {w : List Dir} :
      Contains A w V → Contains (.pi A B) (.dom :: w) V
  | cod {A B V : Tm S} {w : List Dir} {l : Prop} :
      Contains B w V → Contains (.pi A B) (.cod l :: w) V
  | conv {T U V : Tm S} {w : List Dir} :
      Conv T U → Contains U w V → Contains T w V

theorem Contains.full (h : Contains T w V) (p : Full z V) : Full (w ++ z) T := by
  induction h with
  | leaf τ => exact p.sub τ
  | dom _ ih =>
    obtain ⟨_, r, a⟩ := ih p
    exact ⟨_, .pi r .refl, .dom a⟩
  | cod _ ih =>
    obtain ⟨_, r, a⟩ := ih p
    exact ⟨_, .pi .refl r, .cod a⟩
  | conv c _ ih => exact (ih p).conv c.symm

theorem transfer {σ : Nat → Tm S} (c : Chain P Γ T w V) (d : Contains (T.sub σ) w V)
    (p : Full z V) : Full (w ++ z) T :=
  fullOfInstance (c.prepend p.possible) (d.full p)

theorem repeatFull {σ : Nat → Tm S} (c : Chain P Γ T w T) (d : Contains (T.sub σ) w T)
    (p : Red T U) (n : Nat) : Full (copies w n) U := by
  have go : Full (copies w n) T := by
    induction n with
    | zero => exact ⟨_, .refl, .nil⟩
    | succ _ ih => exact transfer c d ih
  exact go.conv (.red p)

theorem noBound {σ : Nat → Tm S} (c : Chain P Γ T w T) (d : Contains (T.sub σ) w T)
    (p : Red T U) (n : Nat) : ∃ V, Red U V ∧ n ≤ height V := by
  obtain ⟨_, r, x⟩ := repeatFull c d p n
  refine ⟨_, r, Nat.le_trans ?_ (bound x)⟩
  clear x
  induction n with
  | zero => exact Nat.zero_le _
  | succ _ ih =>
    rw [copies, List.length_append, Nat.add_comm w.length]
    exact Nat.add_le_add ih c.positive

theorem noNormal {σ : Nat → Tm S} (c : Chain P Γ T w T) (d : Contains (T.sub σ) w T)
    (p : Red T U) (normal : ∀ {V}, Red U V → V = U) : False := by
  obtain ⟨_, q, r⟩ := noBound c d p (height U + 1)
  rw [normal q] at r
  exact Nat.not_succ_le_self _ r

end FrontierResearch.Disjoint
