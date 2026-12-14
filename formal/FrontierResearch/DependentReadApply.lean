import FrontierResearch.DependentReadTrace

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


/-- A trace whose source is a product ends at a product, with another
    trace after supplying any ordinarily compatible actual. -/
theorem expose (z : Valid P .only Z) (v : Scheme P e Z μ X)
    (c : Conv (pi A B) (X.sub σ)) (d : MapTo P .ordinary Z Γ σ)
    (l : Watch μ (pi A B) σ) (h : D P Γ a V) (p : Conv V A) :
    ∃ L Y, X.sub σ = pi L Y ∧ Conv V L ∧ Trace P e Γ (B.inst a) (Y.inst a) := by
  cases v with
  | leaf y _ =>
    obtain ⟨_, k, b⟩ := l y
    exact ⟨_, _, (k.last b.symm).symm, p, .same⟩
  | base =>
    obtain ⟨_, j, t⟩ := c.join
    obtain ⟨_, _, eq, _⟩ := j.pi_inv
    rw [t.fromSort] at eq
    cases eq
  | arrow _ i v =>
    rw [NormalTelescope.arrSub] at c ⊢
    obtain ⟨u, t⟩ := piParts c
    have q := convSub t (single a)
    rw [← inst, ← inst, inst_ren_succ] at q
    refine ⟨_, _, rfl, p.trans u, ?_⟩
    rw [inst_ren_succ]
    refine .result z v q d ?_
    intro k path y
    obtain ⟨_, w, eq⟩ := l (i y)
    exact w.next eq.symm a
  | bind x _ i j v =>
    obtain ⟨u, t⟩ := piParts c
    have eq := p.trans u
    have y := Has.conv rfl h (transport (Subject.sound x) d) eq
    have q := convSub t (single a)
    rw [← inst, ← inst, pushSub] at q
    refine ⟨_, _, rfl, eq, ?_⟩
    rw [pushSub]
    exact .result (z.extend x) v q (useMap d x y) (l.next t a i j)

theorem Trace.expose (u : Trace P e Γ (pi A B) U) (h : D P Γ a V) (p : Conv V A) :
    ∃ X Y, U = pi X Y ∧ Conv V X ∧ Trace P e Γ (B.inst a) (Y.inst a) := by
  generalize eq : pi A B = M at u
  cases u with
  | same => exact ⟨_, _, eq.symm, p, .same⟩
  | result z v c d y =>
    rw [← eq] at c y
    exact DependentRead.expose z v c d y h p
  | cod d z =>
    cases eq
    exact ⟨_, _, rfl, p, z.move (Barrier.one (.conv rfl h d p))⟩

theorem Trace.apply (g : R P Γ f U) (h : R P Γ a V)
    (u : Trace P e Γ (pi A B) U) (t : Trace P e Γ A V) :
    ∃ W, Trace P e Γ (B.inst a) W ∧ R P Γ (app f a) W := by
  obtain ⟨_, _, rfl, k, l⟩ := u.expose (Subject.sound h) t.conv.symm
  exact ⟨_, l, applyConv g h k⟩

end FrontierResearch.DependentRead
