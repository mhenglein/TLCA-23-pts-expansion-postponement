import FrontierResearch.VisibleArgumentProject

namespace FrontierResearch.VisibleArgument
open Tm Regular
open DependentTransport (Matchable)
open BareResult (Bare)
universe u
variable {S : Type u} {P : Spec S} {Γ Z Δ : List (Tm S)} {p s t : S} {T m n A g B b : Tm S}
  {σ : Nat → Tm S} {i j k l : Nat} {d : Tm S}

def Matches (P : Spec S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) :=
  ∀ {i T}, Lookup Γ i T → Matchable P Δ (σ i) (T.sub σ)

theorem Matches.extend (w : Matches P Γ Δ σ) (z : R P Δ (A.sub σ) (sort s)) :
    Matches P (A :: Γ) (A.sub σ :: Δ) (lift σ) := by
  intro i T h
  cases h with
  | zero => rw [sub_ren_succ]; exact .exact (.start z)
  | succ l => rw [sub_ren_succ]; exact (w l).up z

theorem bare (d : R P Z m T) (n : Bare m) (v : Valid P .only Γ) (w : Matches P Z Γ σ) :
    Matchable P Γ (m.sub σ) (T.sub σ) := by
  induction d generalizing Γ σ with
  | ax t => exact .exact (v.sorts t)
  | start t => exact w .zero
  | wk x y i _ =>
    rw [sub_ren, sub_ren]
    have h := n.rename Nat.pred
    rw [Thin.lower] at h
    apply i h v
    intro j T l
    have g := w (.succ l)
    rwa [sub_ren] at g
  | prod x y r i j =>
    cases n with
    | prod l k =>
      have g := (i l v w).normal .sort
      exact .exact (.prod g ((j k (v.extend g) (w.extend g)).normal .sort) r)
  | abs => cases n
  | app _ _ i j =>
    cases n with
    | app p q =>
      rw [sub_inst]
      exact (i p v w).call (j q v w)
  | reduce _ _ r i => exact (i n v w).project (r.sub _)
  | conv h => cases h

theorem atBare (x : R P (A :: Γ) B (sort s)) (n : Bare B) (v : Valid P .only Γ)
    (j : Matchable P Γ b A) : R P Γ (B.inst b) (sort s) := by
  refine (bare x n v (σ := single b) ?_).normal .sort
  intro i T l
  cases l with
  | zero => rw [← inst, inst_ren_succ]; exact j
  | succ g => rw [← inst, inst_ren_succ]; exact .exact (v.vars g)

end FrontierResearch.VisibleArgument
