import FrontierResearch.InteriorSupplySame

namespace FrontierResearch.InteriorSupply
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules Tel Supply applyConv prod feed closed closedRen closeProd tail)
open BareResult (Bare)
open Uniqueness (Functional)
open VisibleArgument (Matches AtHead)
open NormalReturn (arr)
open HeadCall (CanType)
open ExtraArgument.Fixed (NF)
open Uniqueness (view piParts)
open FreshApplied (Fresh Chain)
open VisibleArgument (Seen)
open Delay (advance)
open SingleChange (SomeSort)
open ActualIdentity (ident Crossing)
open PredicateBinder (delay)
open TwoActual (sample Input)
open ClosedReturn (Lost)
open MarkedStop (Hide)
open PolyReturn (push pushSub pushSucc pushZero point restore)
open DependentRead (maps Trace Steps Images Output substitute Family Allows Event Pass)
open ResidualCall (Source From Mark Site Returns Failure Block Fits Answer Round Change First Through LateFailures Hit Actual)
open HeadFrame (mass)
open NormalTelescope (abs seven sevenNF closeAbs)
open ActualIdentity (Cut copy applyLast old)
open HeadCall (Recover)
open VisibleArgument (Position Suffix Obstruction)
open NormalTelescope (skip finish Blocks wrap)
open ActualIdentity (body hvar uvar useAt)
open DomainDescent (slot Original Located Split Head Request Good Safe Shut Inverted)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z Ξ Ξ₁ Ξ₂ : List (Tm S)} {e p q s t o : S}
  {A B C L X Y T U V W I E F G M N D₀ J K O R₀ : Tm S}
  {p₀ u v a b c d f g h m n r w x y z : Tm S} {args rest : List (Tm S)}
  {σ τ δ ε : Nat → Tm S} {ρ ψ : Nat → Nat} {i j k l lo : Nat} {H H₁ H₂ H₃ : Source S} {F₀ G₀ : Tm S → Prop} {K₀ L₀ : Tm S → Tm S}

theorem pending (r : Rules P e) (z : Tel P (Δ ++ A :: Ξ))
    (x : R P (Δ ++ A :: Ξ) E (sort e)) (d : Supply P (Δ ++ A :: Ξ) Γ σ) :
    D P Γ (redex (ann Δ σ A) (inner Δ σ E) (σ Δ.length))
      ((prod Δ (sort e)).sub (skip Δ σ)) := by
  have t := abstracted (Δ := Δ ++ [A]) (Ξ := Ξ) r
    (by simpa using z) (m := E) (by simpa using x) (T := sort e)
    (by simpa using z.valid.sorts r.ax)
  rw [DomainDescent.absOuter, DomainDescent.prodOuter] at t
  have p := earlierMap (d.ordinary z)
  have k := transport (Subject.sound t) (Regular.tail p)
  have a := p.vars .zero
  rw [sub_ren] at a
  rw [sub, sub] at k
  have u := Has.app k a
  rw [← finish (prod Δ (sort e)) (skip Δ σ)]
  have eq : σ Δ.length = skip Δ σ 0 := by simp [skip]
  rw [eq]
  exact u

theorem sortAt (w : Fresh P e) (x : D P Γ f (sort e)) (y : CanType P Γ f) :
    R P Γ f (sort e) := by
  obtain ⟨_, a⟩ := y
  obtain ⟨p, q⟩ := ProductHead.someSort a x
  have h := SortPaths.joint (Subject.sound q) x (.red .refl)
  rw [← w.isolated _ h]
  exact q

theorem bareRetained (w : Fresh P e) (z : Tel P (Δ ++ A :: Ξ))
    (x : R P (Δ ++ A :: Ξ) E (sort e)) (d : Supply P (Δ ++ A :: Ξ) Γ σ)
    (h : NoPrefix P Γ Δ σ (residual Δ σ E))
    (t : Red (redex (ann Δ σ A) (inner Δ σ E) (σ Δ.length)) n) (u : CanType P Γ n) :
    ∃ L c, n = redex L c (σ Δ.length) ∧ Survives P Γ Δ σ E A L c ∧
      R P Γ (feed Δ σ n) (sort e) := by
  have y := pending w.base z x d
  obtain ⟨p, g⟩ := transportFeed (younger d) (youngerMap (d.ordinary z)) y
  have full := g t u
  have a : ¬ Red ((inner Δ σ E).inst (σ Δ.length)) n := by
    intro k
    rw [contractum] at k
    exact h.bare ⟨_, k, u⟩
  have v := d.nf Δ.length (by simp)
  have b : Supply P [] Γ σ := ⟨d.valid, (by intro _ k; cases k), fun l => by cases l⟩
  obtain ⟨L, c, k, l, eq⟩ := retained b v t a
  change n = redex L c _ at eq
  subst n
  have j := l.sub (single (σ Δ.length))
  rw [← inst, contractum] at j
  have f : NoPrefix P Γ Δ σ (c.inst (σ Δ.length)) := h.reduced j
  exact ⟨_, _, rfl, ⟨k, l, full, miss k u f.bare, f⟩,
    sortAt w (Subject.reduction p (NormalTelescope.feedRed Δ σ t)) full⟩

end FrontierResearch.InteriorSupply
