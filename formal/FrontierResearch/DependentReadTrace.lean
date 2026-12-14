import FrontierResearch.DependentReadWatch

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

inductive Trace (P : Spec S) (e : S) : List (Tm S) → Tm S → Tm S → Prop
  | same {Γ T : _} : Trace P e Γ T T
  | result {Γ Z T B μ σ : _} : Valid P .only Z → Scheme P e Z μ B →
      Conv T (B.sub σ) → MapTo P .ordinary Z Γ σ → Watch μ T σ → Trace P e Γ T (B.sub σ)
  | cod {Γ A B U p : _} : D P Γ A (sort p) → Trace P e (A :: Γ) B U →
      Trace P e Γ (pi A B) (pi A U)

theorem Trace.conv (h : Trace P e Γ T U) : Conv T U := by
  induction h with
  | same => exact .red .refl
  | result _ _ c _ _ => exact c
  | cod _ _ j => exact Uniqueness.piCod _ j

theorem Trace.move (h : Trace P e Γ T U) (d : MapTo P .ordinary Γ Δ σ) :
    Trace P e Δ (T.sub σ) (U.sub σ) := by
  induction h generalizing Δ σ with
  | same => exact .same
  | result z v c y h =>
    have t := convSub c σ
    rw [sub_sub] at t ⊢
    exact .result z v t (maps y d) (h.move _)
  | cod x _ f =>
    have a := transport x d
    exact .cod a (f (extend d a))

theorem Trace.up (h : Trace P e Γ T U) (x : R P Γ A (sort s)) :
    Trace P e (A :: Γ) (sh T) (sh U) := by
  let σ := fun i => (var (i+1) : Tm S)
  have a := Subject.sound x
  have d : MapTo P .ordinary Γ (A :: Γ) σ := by
    refine ⟨(valid a).extend a, ?_⟩
    intro i X l
    unfold σ
    rw [← ren_as_sub]
    exact .wk ((valid a).vars l) a
  simp only [sh, ren_as_sub]
  exact h.move d

theorem Trace.project (h : Trace P e Γ T U) (r : Red T V) :
    ∃ W, Trace P e Γ V W ∧ Red U W := by
  induction h generalizing V with
  | same => exact ⟨_, .same, r⟩
  | @result _ _ _ B _ _ z v c u x =>
    obtain ⟨_, l, g⟩ := x.red r
    have w := point B l
    exact ⟨_, .result z v ((Conv.red r).symm.trans (c.trans (.red w)))
      (advanceMap z u l) g, w⟩
  | cod d _ f =>
    obtain ⟨_, _, rfl, l, t⟩ := r.pi_inv
    obtain ⟨_, g, b⟩ := f t
    have z := g.move (VisibleArgument.lowerMap d l)
    rw [sub_id, sub_id] at z
    exact ⟨_, .cod (Subject.reduction d l) z, .pi l b⟩

theorem Trace.sorted (h : Trace P e Γ T U) (w : Fresh P e) (x : R P Γ T (sort p)) :
    R P Γ U (sort p) := by
  induction h generalizing p with
  | same => exact x
  | result _ v c d y => exact restore w c x (v.typed w (valid x) d (y.read x))
  | cod _ _ j =>
    obtain ⟨_, _, a, b, rule⟩ := Pair.form x
    exact .prod a (j b) rule



end FrontierResearch.DependentRead
