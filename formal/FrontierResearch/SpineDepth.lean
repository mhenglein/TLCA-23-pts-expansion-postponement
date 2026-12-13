import FrontierResearch.Saturation

/-! Follow a word in the product tree. A marked codomain step may also
    end the walk later, precisely at an occurrence headed by its binder. -/
namespace FrontierResearch.SpineDepth
open Tm Saturation
universe u
variable {S : Type u} {t u m a b x y A B : Tm S} {i j : Nat}

inductive Dir
  | dom
  | cod (active : Prop)

abbrev Mask := Nat → Prop
def empty : Mask := fun _ => False
def push (E : Mask) (l : Prop) : Mask
  | 0 => l
  | n+1 => E n

def Live (a : Tm S) := (∃ L t, Red a (lam L t)) ∨ (∃ X Y, Red a (pi X Y))

theorem inertHead (h : AtHead i a) : ¬ Live a := by
  rintro (⟨_, _, d⟩ | ⟨_, _, d⟩) <;> cases h.red d

theorem inertSort (s : S) : ¬ Live (sort s) := by
  rintro (⟨_, _, d⟩ | ⟨_, _, d⟩) <;> cases d.fromSort

inductive Seen : Mask → List Dir → Tm S → Prop
  | nil {E m} : Seen E [] m
  | dom {E w A B} : Seen E w A → Seen E (.dom :: w) (.pi A B)
  | cod {E w A B l} : Seen (push E l) w B → Seen E (.cod l :: w) (.pi A B)
  | hit {E : Mask} {w i m} : E i → AtHead i m → Seen E w m

def Can (E : Mask) (w : List Dir) (t : Tm S) : Prop := ∃ u, Red t u ∧ Seen E w u

variable {E F : Mask} {w : List Dir} {l : Prop} {ρ : Map}

theorem Seen.red (h : Seen E w t) (p : Red t u) : Seen E w u := by
  induction h generalizing u with
  | nil => exact .nil
  | hit e g => exact .hit e (g.red p)
  | dom _ ih =>
    obtain ⟨_, _, rfl, v, _⟩ := p.pi_inv
    exact .dom (ih v)
  | cod _ ih =>
    obtain ⟨_, _, rfl, _, v⟩ := p.pi_inv
    exact .cod (ih v)

theorem Can.conv (h : Can E w t) (c : Conv t u) : Can E w u := by
  obtain ⟨_, d, g⟩ := h
  obtain ⟨_, p, q⟩ := Conv.join (c.symm.trans (.red d))
  exact ⟨_, p, g.red q⟩

theorem Can.dom (h : Can E w A) : Can E (.dom :: w) (pi A B) := by
  obtain ⟨_, p, g⟩ := h
  exact ⟨_, .pi p .refl, .dom g⟩

theorem Can.cod (h : Can (push E l) w B) : Can E (.cod l :: w) (pi A B) := by
  obtain ⟨_, p, g⟩ := h
  exact ⟨_, .pi .refl p, .cod g⟩

private def Covers (ρ : Map) (E F : Mask) :=
  (∀ i, ρ i = none → E i) ∧ (∀ i j, ρ i = some j → F j → E i)

private theorem coversUp (h : Covers ρ E F) : Covers (up ρ) (push E l) (push F l) := by
  constructor
  · intro i g
    cases i with
    | zero => cases g
    | succ i => exact h.1 i (by simpa only [up, Option.map_eq_none_iff] using g)
  · intro i j g
    cases i with
    | zero => cases g; exact id
    | succ i =>
      rw [up] at g
      cases e : ρ i with
      | none => rw [e] at g; cases g
      | some k => rw [e] at g; cases g; exact h.2 i k e

private theorem headFits (f : Fits ρ m t) (h : Covers ρ E F) (e : F j) (g : AtHead j t) :
    ∃ i, E i ∧ AtHead i m := by
  induction g generalizing m with
  | var =>
    cases f with
    | hole p k => exact ⟨_, h.1 _ p, k⟩
    | var p => exact ⟨_, h.2 _ _ p e, .var⟩
  | app _ ih =>
    cases f with
    | hole p k => exact ⟨_, h.1 _ p, k⟩
    | app k _ =>
      obtain ⟨_, v, z⟩ := ih k
      exact ⟨_, v, .app z⟩

private theorem readFits (f : Fits ρ m t) (h : Covers ρ E F) (d : Seen F w t) :
    Seen E w m := by
  induction d generalizing E ρ m with
  | nil => exact .nil
  | hit e g =>
    obtain ⟨_, v, z⟩ := headFits f h e g
    exact .hit v z
  | dom _ ih =>
    cases f with
    | hole p k => exact .hit (h.1 _ p) k
    | pi k _ => exact .dom (ih k h)
  | cod _ ih =>
    cases f with
    | hole p k => exact .hit (h.1 _ p) k
    | pi _ k => exact .cod (ih k (coversUp h))

/-- On abstracting all images of a simultaneous substitution, any new
    permission to stop is on a free head of the original term. -/
theorem readFree {σ : Nat → Tm S} (d : Can empty w (m.sub σ)) :
    Can (fun _ => True) w m := by
  obtain ⟨_, r, v⟩ := d
  have h : Fits (fun _ => none) m (m.sub σ) :=
    substitutionFits (by intro _ _ e; cases e) m
  obtain ⟨_, q, f⟩ := simulate h r
  exact ⟨_, q, readFits f ⟨fun _ _ => trivial, fun _ _ _ _ => trivial⟩ v⟩

private theorem readLive (p : Live a) (d : Can empty w (b.inst a)) :
    Can (push empty (Live a)) w b := by
  obtain ⟨_, r, v⟩ := d
  obtain ⟨_, q, f⟩ := simulate (instanceFits b a) r
  refine ⟨_, q, readFits f ⟨?_, ?_⟩ v⟩
  · intro i e
    cases i with
    | zero => exact p
    | succ => cases e
  · intro _ _ _ bad; cases bad

/- If the actual argument has no lambda or product reduct, it cannot
   open an extra path. Protect variables bound by later codomain moves. -/
private structure Safe (σ : Nat → Tm S) (E F : Mask) : Prop where
  rigid : ∀ i A B, σ i ≠ pi A B
  heads : ∀ i j, AtHead j (σ i) → F j → E i

private theorem renHead (h : AtHead j (t.ren Nat.succ)) :
    ∃ i, j = i+1 ∧ AtHead i t := by
  induction t with
  | var => cases h; exact ⟨_, rfl, .var⟩
  | app _ _ ih _ =>
    cases h with
    | app g =>
      obtain ⟨_, e, v⟩ := ih g
      exact ⟨_, e, .app v⟩
  | _ => cases h

private theorem Safe.upward {σ : Nat → Tm S} (h : Safe σ E F) :
    Safe (lift σ) (push E l) (push F l) := by
  constructor
  · intro i A B e
    cases i with
    | zero => cases e
    | succ i =>
      rw [lift] at e
      cases p : σ i with
      | pi => exact h.rigid i _ _ p
      | _ => rw [p] at e; cases e
  · intro i j g
    cases i with
    | zero => cases g; exact id
    | succ i =>
      obtain ⟨_, rfl, v⟩ := renHead g
      exact h.heads _ _ v

private theorem safeHead {σ : Nat → Tm S} (h : Safe σ E F) (e : F j)
    (g : AtHead j (t.sub σ)) : ∃ i, E i ∧ AtHead i t := by
  induction t with
  | var => exact ⟨_, h.heads _ _ g e, .var⟩
  | app _ _ ih _ =>
    cases g with
    | app u =>
      obtain ⟨_, p, v⟩ := ih u
      exact ⟨_, p, .app v⟩
  | _ => cases g

private theorem readSafe {σ : Nat → Tm S} (h : Safe σ E F) (d : Seen F w (t.sub σ)) :
    Seen E w t := by
  generalize z : t.sub σ = m at d
  induction d generalizing t σ E with
  | nil => exact .nil
  | hit e g =>
    rw [← z] at g
    obtain ⟨_, p, v⟩ := safeHead h e g
    exact .hit p v
  | dom _ ih =>
    cases t with
    | var i => exact (h.rigid i _ _ z).elim
    | pi => cases z; exact .dom (ih h rfl)
    | _ => cases z
  | cod _ ih =>
    cases t with
    | var i => exact (h.rigid i _ _ z).elim
    | pi => cases z; exact .cod (ih h.upward rfl)
    | _ => cases z

theorem reflect (d : Can empty w (b.inst a)) : Can (push empty (Live a)) w b := by
  obtain ⟨_, r, v⟩ := d
  rcases Functions.split r with ⟨_, _, p⟩ | ⟨y, z, by', az, q⟩
  · exact readLive (.inl ⟨_, _, p⟩) ⟨_, r, v⟩
  cases e : z with
  | pi => exact readLive (.inr ⟨_, _, by rw [e] at az; exact az⟩) ⟨_, r, v⟩
  | _ =>
    refine ⟨y, by', readSafe (σ := single z) ⟨?_, ?_⟩ (v.red q)⟩
    · intro i A B p
      cases i with
      | succ => cases p
      | zero => rw [single, e] at p; cases p
    · intro _ _ _ bad; cases bad

end FrontierResearch.SpineDepth
