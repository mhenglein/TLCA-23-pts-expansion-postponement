import FrontierResearch.ResidualCallMark

namespace FrontierResearch.ResidualCall
open Tm Regular
open NormalTelescope (prod)
open Uniqueness (view)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {p s t : S} {A T U : Tm S}
  {u a b c d f g m n r x y : Tm S} {σ τ : Nat → Tm S} {i j l : Nat} {H : Source S}

structure PairMap (P : Spec S) (H : Source S) (Γ Δ : List (Tm S)) (σ τ : Nat → Tm S) :
    Prop where
  map : MapTo P .ordinary Γ Δ σ
  hit : ∀ {i U}, Lookup Γ i U → Mark P H Δ (σ i) (τ i)

theorem PairMap.up (d : PairMap P H Γ Δ σ τ) (x : D P Γ A (sort s)) :
    PairMap P H (A :: Γ) (A.sub σ :: Δ) (lift σ) (lift τ) where
  map := extend d.map (transport x d.map)
  hit l := by
    cases l with
    | zero => exact .var
    | succ g => exact (d.hit g).wk (d.map.vars g) (transport x d.map)

theorem Mark.sub (r : Mark P H Γ m n) (x : D P Γ m T)
    (d : PairMap P H Γ Δ σ τ) : Mark P H Δ (m.sub σ) (n.sub τ) := by
  induction r generalizing Δ σ τ T with
  | var => cases view x with | varAt l _ => exact d.hit l
  | sort => exact .sort
  | app _ _ i j =>
    cases view x with
    | app f a _ => exact .app (i f d) (j a d)
  | lam _ _ i j =>
    cases view x with
    | abs b p _ =>
      obtain ⟨_, a⟩ := domain p
      exact .lam (i a d) (j b (d.up a))
  | pi _ _ i j =>
    cases view x with
    | prod a b _ _ => exact .pi (i a d) (j b (d.up a))
  | beta g _ _ i j =>
    obtain ⟨_, _, a, b, u⟩ := call x
    rw [sub_inst]
    exact .beta (g.move d.map) (i b (d.up a)) (j u d)

theorem Mark.inst (r : Mark P H (A :: Γ) b d) (t : Mark P H Γ a c)
    (x : D P (A :: Γ) b T) (y : D P Γ a A) :
    Mark P H Γ (b.inst a) (d.inst c) := by
  apply r.sub x (σ := single a) (τ := single c)
  refine ⟨Barrier.one y, ?_⟩
  intro i U l
  cases l with
  | zero => exact t
  | succ => exact .var

end FrontierResearch.ResidualCall
