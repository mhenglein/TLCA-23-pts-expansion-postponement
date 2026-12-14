import FrozenProject

namespace FrontierResearch.Frozen
open Tm Regular
open NormalTelescope (applyConv)
open Uniqueness (piParts)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {G Γ Δ Z : List (Tm S)} {s t : S} {A B X Y T U V W F : Tm S}
  {u v a b c f g h n r x y z m : Tm S} {σ τ : Nat → Tm S} {i j l : Nat}
open Uniqueness (view)
open ResidualCall (Source Site call reflMap)
variable {H : Source S} {d M N : Tm S} {ρ : Nat → Nat} {p q o : S}

theorem Answer.cut (x : Answer P G Γ m T) (r : Red T U) : Answer P G Γ m U := by
  obtain ⟨_, h, y⟩ := x
  exact ⟨_, h.cut r, y⟩

def Reply (P : Spec S) (G : List (Tm S)) (H : Source S) (Γ Δ : List (Tm S)) (m T : Tm S) :=
  ∃ U, Mark P G H Γ T U ∧ Answer P G Δ m U

/-- A condition on the result of each particular residual application.
    Only reduction-only applications can make a request. -/
def Returns (P : Spec S) (G : List (Tm S)) (H : Source S) :=
  ∀ {Γ A b a T}, From P G H Γ A b a → R P (Γ ++ G) (app (lam A b) a) T → Answer P G Γ (b.inst a) T

theorem Reply.finish (x : Reply P G H Γ Δ m T) : ∃ U, Red T U ∧ R P (Δ ++ G) m U := by
  obtain ⟨_, t, y⟩ := x
  obtain ⟨_, l, h⟩ := y.finish
  exact ⟨_, t.red.trans l, h⟩

theorem Reply.sort (x : Reply P G H Γ Δ m (Tm.sort s)) : R P (Δ ++ G) m (Tm.sort s) := by
  obtain ⟨_, h, y⟩ := x.finish
  rwa [h.fromSort] at y

theorem Reply.project (x : Reply P G H Γ Δ m T) (r : Red T U) (k : D P (Γ ++ G) f T) :
    Reply P G H Γ Δ m U := by
  rcases regular k with ⟨_, rfl⟩ | ⟨_, d⟩
  · rwa [r.fromSort]
  obtain ⟨_, t, y⟩ := x
  obtain ⟨_, g, l⟩ := t.project r d
  exact ⟨_, g, y.cut l⟩

theorem Reply.apply (x : Reply P G H Γ Δ f (pi A B)) (y : Reply P G H Γ Δ b A)
    (t : Mark P G H Γ a b) (d : D P (Γ ++ G) g (pi A B)) (k : D P (Γ ++ G) a A) :
    Reply P G H Γ Δ (app f b) (B.inst a) := by
  rcases regular d with ⟨_, e⟩ | ⟨_, p⟩
  · cases e
  obtain ⟨_, l⟩ := codomain p
  obtain ⟨_, j, u⟩ := x
  obtain ⟨_, z, _, h, v⟩ := y
  cases j with
  | pi r s =>
    have c := h.conv.symm.trans ((Conv.red z.red).symm.trans (.red r.red))
    obtain ⟨_, q, w⟩ := u
    obtain ⟨_, _, o, i, f⟩ := q.feed v c
    exact ⟨_, s.inst t l k, _, f, applyConv (.reduce rfl w o) v i⟩

theorem Reply.beta (x : Reply P G H Γ Δ (app (lam A b) a) T)
    (h : Returns P G H) (o : From P G H Δ A b a) : Reply P G H Γ Δ (b.inst a) T := by
  obtain ⟨_, j, _, l, g⟩ := x
  obtain ⟨_, k, y⟩ := h o g
  exact ⟨_, j, _, l.trans k, y⟩

structure Env (P : Spec S) (G : List (Tm S)) (H : Source S) (Z Γ Δ : List (Tm S)) (ρ : Nat → Nat) : Prop where
  valid : Valid P .only (Δ ++ G)
  map : MapTo P .ordinary Z (Γ ++ G) (fun i => var (ρ i))
  change : Shift P G Γ Δ var
  get : ∀ {i T}, Lookup Z i T → ∃ U, Mark P G H Γ (T.ren ρ) U ∧ R P (Δ ++ G) (var (ρ i)) U

theorem Env.sound (w : Env P G H Z Γ Δ ρ) (x : R P Z m T) :
    D P (Γ ++ G) (m.ren ρ) (T.ren ρ) := by
  rw [ren_as_sub, ren_as_sub]
  exact transport (Subject.sound x) w.map

theorem Env.older (w : Env P G H (A :: Z) Γ Δ ρ) :
    Env P G H Z Γ Δ (fun i => ρ (i+1)) where
  valid := w.valid
  map := Regular.tail w.map
  change := w.change
  get h := by
    have g := w.get (.succ h)
    rwa [ren_ren] at g

theorem Env.up (w : Env P G H Z Γ Δ ρ) (a : R P Z A (sort p))
    (u : Mark P G H Γ (A.ren ρ) X) (x : R P (Δ ++ G) X (sort s)) :
    Env P G H (A :: Z) (A.ren ρ :: Γ) (X :: Δ) (under ρ) where
  valid := w.valid.extend x
  map := by
    have k : (fun i => (var (under ρ i) : Tm S)) = lift (fun i => var (ρ i)) := by
      funext i; cases i <;> rfl
    rw [ren_as_sub, k]
    exact extend w.map (transport (Subject.sound a) w.map)
  change := by
    have z : D P (Δ ++ G) (A.ren ρ) (sort p) := by
      simpa only [sub_id, ren] using transport (w.sound a) w.change.ordinary
    have y := Subject.sound x
    refine ⟨⟨w.change.ordinary.valid.extend y, ?_⟩, ?_⟩
    case refine_2 =>
      intro i
      simp only [List.length_cons, Nat.add_succ]
      exact congrArg (fun t => Tm.ren Nat.succ t) (w.change.fixed i)
    intro i T l
    rw [sub_id]
    cases l with
    | zero => exact .conv rfl (.start y) (.wk z y) (.symm (.red (u.red.ren _)))
    | succ g =>
      have k := w.change.ordinary.vars g
      rw [sub_id] at k
      exact .wk k y
  get l := by
    cases l with
    | zero =>
      rw [DependentDomain.raisedEq]
      exact ⟨_, u.wk (w.sound a) (w.sound a), .start x⟩
    | succ g =>
      obtain ⟨_, r, y⟩ := w.get g
      rw [DependentDomain.raisedEq]
      have k := w.map.vars g
      rw [← ren_as_sub] at k
      rcases regular k with ⟨_, z⟩ | ⟨_, d⟩
      · rw [z] at r ⊢
        cases r
        exact ⟨_, .sort, .wk y x⟩
      · exact ⟨_, r.wk d (w.sound a), .wk y x⟩

theorem initial (v : Valid P .only (Γ ++ G)) : Env P G H (Γ ++ G) Γ Γ id := by
  have k := reflMap (P := P) (Γ := Γ ++ G)
    ⟨fun h => Subject.sound (v.sorts h), fun h => Subject.sound (v.vars h)⟩
  refine ⟨v, k, ⟨k, fun _ => rfl⟩, ?_⟩
  intro i T h
  rw [Spines.renId]
  exact ⟨_, .id _, v.vars h⟩

end FrontierResearch.Frozen
