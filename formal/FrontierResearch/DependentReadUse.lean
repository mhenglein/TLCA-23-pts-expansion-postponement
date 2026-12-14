import FrontierResearch.DependentReadApply

namespace FrontierResearch.DependentRead
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules Tel applyConv)
open NormalReturn (arr)
open HeadCall (CanType)
open ExtraArgument.Fixed (NF)
open Uniqueness (view piParts)
open FreshApplied (Fresh)
open VisibleArgument (Seen)
open MarkedStop (Hide)
open PolyReturn (push pushSub pushSucc pushZero point restore)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ : List (Tm S)} {e p q s t o : S}
  {A B C L X Y T U V W I E F G M N D₀ J K O R₀ : Tm S}
  {p₀ u v a b c d f g h m n r w x y z : Tm S} {args rest : List (Tm S)}
  {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat} {i j k l lo : Nat}
  {path : Address} {μ ν : Nat → Option Address}

def Output (P : Spec S) (e : S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∃ V, Trace P e Γ T V ∧ R P Γ m V

theorem Output.finish (h : Output P e Γ m T) : ∃ V, Red T V ∧ R P Γ m V := by
  obtain ⟨_, k, y⟩ := h
  obtain ⟨_, g, j⟩ := k.conv.join
  exact ⟨_, g, .reduce rfl y j⟩

theorem Output.sort (h : Output P e Γ m (sort s)) : R P Γ m (sort s) := by
  obtain ⟨_, k, y⟩ := h.finish
  rwa [k.fromSort] at y

structure Images (P : Spec S) (e : S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  valid : Valid P .only Γ
  get : ∀ {j A}, Lookup Z j A → Output P e Γ (σ j) (A.sub σ)

theorem Images.tail (h : Images P e (A :: Z) Γ σ) :
    Images P e Z Γ (NormalTelescope.tail σ) where
  valid := h.valid
  get l := by
    have v := h.get (.succ l)
    rwa [sub_ren] at v

theorem Images.up (h : Images P e Z Γ σ) (x : R P Γ (A.sub σ) (sort s)) :
    Images P e (A :: Z) (A.sub σ :: Γ) (lift σ) where
  valid := h.valid.extend x
  get l := by
    cases l with
    | zero => rw [sub_ren_succ]; exact ⟨_, .same, .start x⟩
    | succ l =>
      obtain ⟨_, t, y⟩ := h.get l
      rw [sub_ren_succ]
      exact ⟨_, t.up x, .wk y x⟩

theorem substitute (w : Fresh P e) (d : R P Z m T) (h : Images P e Z Γ σ) :
    Output P e Γ (m.sub σ) (T.sub σ) := by
  induction d generalizing Γ σ with
  | ax k => exact ⟨_, .same, h.valid.sorts k⟩
  | start => exact h.get .zero
  | wk _ _ t _ =>
    rw [sub_ren, sub_ren]
    exact t h.tail
  | prod _ _ rule t u =>
    have y := (t h).sort
    exact ⟨_, .same, .prod y (u (h.up y)).sort rule⟩
  | abs _ _ t u =>
    have y := (u h).sort
    obtain ⟨_, _, a, b, rule⟩ := Pair.form y
    obtain ⟨_, k, x⟩ := t (h.up a)
    exact ⟨_, .cod (Subject.sound a) k, .abs x (.prod a (k.sorted w b) rule)⟩
  | app _ _ t u =>
    obtain ⟨_, k, y⟩ := t h
    obtain ⟨_, l, x⟩ := u h
    rw [sub_inst]
    exact Trace.apply y x k l
  | conv e => cases e
  | reduce _ _ r t =>
    obtain ⟨_, k, y⟩ := t h
    obtain ⟨_, l, p⟩ := k.project (r.sub σ)
    exact ⟨_, l, .reduce rfl y p⟩

def empty : Nat → Option Address := fun _ => none

abbrev Family (P : Spec S) (e : S) (B : Tm S) := Scheme P e [] empty B

theorem noVars (v : Valid P .only Γ) : MapTo P .ordinary [] Γ var :=
  ⟨⟨fun y => Subject.sound (v.sorts y), fun g => Subject.sound (v.vars g)⟩,
    fun h => by cases h⟩

theorem formed (w : Fresh P e) (v : Family P e B) : R P [] B (sort e) := by
  have h := v.typed w Tel.nil.valid (noVars Tel.nil.valid) (fun g => by cases g)
  rwa [sub_id] at h

theorem start (v : Family P e B) (c : Conv A B) (y : Valid P .only Γ) :
    Trace P e Γ A B := by
  have h : Conv A (B.sub var) := by rwa [sub_id]
  have x := Trace.result Tel.nil.valid v h (noVars y) (fun g => by cases g)
  rwa [sub_id] at x

theorem replace (w : Fresh P e) (v : Family P e B) (c : Conv A B)
    (y : R P Γ a B) (d : R P (A :: Γ) m U) :
    ∃ V, Red (U.inst a) V ∧ R P Γ (m.inst a) V := by
  apply Output.finish (e := e)
  apply substitute w d
  refine ⟨valid y, ?_⟩
  intro j T l
  rw [← inst]
  cases l with
  | zero => rw [inst_ren_succ]; exact ⟨_, start v c (valid y), y⟩
  | succ g => rw [inst_ren_succ]; exact ⟨_, .same, (valid y).vars g⟩

theorem move (w : Fresh P e) (v : Family P e B) (c : Conv A B)
    (r : Red Y B) (x : R P Γ Y (sort s)) (d : R P (A :: Γ) m T) :
    ∃ U, Red T U ∧ R P (Y :: Γ) m U := by
  have z : Images P e (A :: Γ) (Y :: Γ) var := by
    refine ⟨(valid x).extend x, ?_⟩
    intro j T h
    rw [sub_id]
    cases h with
    | zero => exact ⟨_, (start v c (valid x)).up x, .reduce rfl (.start x) (r.ren _)⟩
    | succ g => exact ⟨_, .same, .wk ((valid x).vars g) x⟩
  have g := (substitute w d z).finish
  rwa [sub_id, sub_id] at g



end FrontierResearch.DependentRead
