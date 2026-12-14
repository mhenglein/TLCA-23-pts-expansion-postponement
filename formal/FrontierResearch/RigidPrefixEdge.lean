import FrontierResearch.RigidPrefixSite

namespace FrontierResearch.RigidPrefix
open Tm Regular
open ResidualCall (Source Site)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {p q s t : S} {A B X Y T V W : Tm S}
  {u v a b c d f g h m n r w x y z : Tm S} {σ : Nat → Tm S} {i j k l : Nat} {H : Source S}

/-- Both expressions retain their concrete roles at the selected call. -/
structure Loss (P : Spec S) (k : Nat) (Γ : List (Tm S)) (A b a T : Tm S) : Prop where
  before : R P Γ (app (lam A b) a) T
  reject : ¬ Answer P k Γ (b.inst a) T

theorem notReady (h : ¬ Ready P k A b a) :
    ∃ l σ X d c Γ T, Fixes k l σ ∧ Red (A.sub σ) X ∧ Red (b.sub (lift σ)) d ∧
      Red (a.sub σ) c ∧ Loss P l Γ X d c T := by
  apply Classical.byContradiction
  intro n
  apply h
  intro l σ X d c Γ T f g t u y
  exact Classical.byContradiction fun w => n ⟨_, _, _, _, _, _, _, f, g, t, u, y, w⟩

structure Refusal (P : Spec S) (k : Nat) (Γ : List (Tm S)) (A a V : Tm S) : Prop where
  sorted : ∃ s, R P Γ A (sort s)
  actual : R P Γ a V
  path : Red A V
  missing : ¬ Answer P k Γ a A

theorem Refusal.block (h : Refusal P k Γ A a V) : ¬ Fits P k A V :=
  fun z => h.missing ⟨_, z, h.actual⟩

theorem Loss.invert (h : Loss P k Γ A b a T) :
    ∃ B V s, R P (A :: Γ) b B ∧ R P Γ (pi A B) (sort s) ∧
      Red (B.inst a) T ∧ Refusal P k Γ A a V := by
  obtain ⟨_, _, f, y, d⟩ := Pair.appInv h.before
  obtain ⟨_, _, r, g, p⟩ := Repair.generation f
  obtain ⟨_, _, eq, t, l⟩ := r.pi_inv
  cases eq
  have u := (l.sub (single a)).trans d
  exact ⟨_, _, _, g, p, u, domain p, y, t, fun x => h.reject ((replace g x).cut u)⟩

/-- The type of the actual fixes the end of the domain path.
    Source and target binders have distinct roles at the chosen site. -/
structure Node (S : Type u) where
  level : Nat
  ctx : List (Tm S)
  ann : Tm S
  arg : Tm S
  chosen : Tm S

def Node.bad (d : Node S) (P : Spec S) :=
  Refusal P d.level d.ctx d.ann d.arg d.chosen

def Edge (P : Spec S) (d w : Node S) :=
  ∃ X Y H σ b T, Red d.ann X ∧ Site H X Y ∧ Red Y d.chosen ∧
    Fits P d.level d.ann X ∧ ¬ Fits P d.level X Y ∧
    Fixes (d.level + H.ctx.length) w.level σ ∧ Red (H.ann.sub σ) w.ann ∧
    Red (H.body.sub (lift σ)) b ∧ Red (H.arg.sub σ) w.arg ∧
    Loss P w.level w.ctx w.ann b w.arg T

theorem advance {v : Node S} (h : v.bad P) : ∃ w, Edge P v w ∧ w.bad P := by
  obtain ⟨_, _, H, t, u, r, z, n, m⟩ := first h.path h.block
  obtain ⟨_, _, _, _, _, _, _, j, g, p, q, x⟩ := notReady (k := v.level + H.ctx.length)
    (A := H.ann) (b := H.body) (a := H.arg) m
  obtain ⟨_, V, _, _, _, _, y⟩ := x.invert
  exact ⟨⟨_, _, _, _, V⟩, ⟨_, _, _, _, _, _, t, u, r, z, n, j, g, p, q, x⟩, y⟩

def Forever (P : Spec S) (v : Node S) :=
  ∃ c : Nat → Node S, c 0 = v ∧ ∀ i, (c i).bad P ∧ Edge P (c i) (c (i+1))

theorem follow {v : Node S} (h : v.bad P) : Forever P v := by
  let W := {x : Node S // x.bad P}
  have g : ∀ x : W, ∃ y : W, Edge P x.val y.val := by
    intro x
    obtain ⟨y, t, a⟩ := advance x.property
    exact ⟨⟨y, a⟩, t⟩
  let c : Nat → W := Nat.rec ⟨v, h⟩ (fun _ x => Classical.choose (g x))
  exact ⟨fun i => (c i).val, rfl, fun i => ⟨(c i).property, Classical.choose_spec (g (c i))⟩⟩

end FrontierResearch.RigidPrefix
