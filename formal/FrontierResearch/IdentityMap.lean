import FrontierResearch.SortedBodySharp

namespace FrontierResearch.IdentityMap
open Tm Regular ContextStep SortWitness
open SortedBody (SortedAt probe)
open NormalIdentity (checker)
open HeadCall (Recover CanType)
open SortArgument (five)
universe u
variable {S : Type u} {P : Spec S} {e : S} {Γ Δ : List (Tm S)}
  {I a b T : Tm S} {σ : Nat → Tm S}

def H (e : S) := lam (sort e) (var 0)
def specialize (e : S) := lift (single (H e))
def F (e : S) := pi (sort e) (sort e)
def abstracted (V : Tm S) := app (var 0) (sh V)
def image (e : S) (V : Tm S) := app (H e) V

/-- Drop only the second NoPi condition of the pointwise theorem.
    A new body may use products first exposed after applying σ. -/
def AllMaps (P : Spec S) (e : S) :=
  ∀ {Γ Δ I a σ b T}, R P Γ I (sort e) → NoPi I →
    CanType P (checker e I :: Γ) (probe e a) → MapTo P .only Γ Δ σ →
    R P (I.sub σ :: Δ) b T →
    Repair.Infer P Δ (b.inst (a.sub σ)) (T.inst (a.sub σ))

/-- Keep the newest variable and send the one before it to the identity.
    The argument is that newest variable. The body is λd:e.x e. -/
def Test (P : Spec S) (e : S) :=
  ∀ {Γ V W T},
    let Ξ := abstracted W :: F e :: Γ
    let Δ := image e W :: Γ
    let I := sh (abstracted V)
    R P Ξ I (sort e) → NoPi I →
    CanType P (checker e I :: Ξ) (probe e (var 0)) →
    MapTo P .only Ξ Δ (specialize e) →
    R P (I.sub (specialize e) :: Δ) (five e) T → Recover P Δ (five e)

theorem restrict (h : AllMaps P e) : Test P e := by
  intro Γ V W T Ξ Δ I i n c w d
  obtain ⟨_,_,g⟩ := h i n c w d
  exact ⟨_,.refl,_,g⟩

theorem sorted (ax : P.ax e e) (rule : P.rule e e e)
    (i : R P Γ I (sort e)) (c : CanType P (checker e I :: Γ) (probe e a)) :
    SortedAt P Γ I a := by
  have z := SortedBody.read ax rule (y := sh (sh a)) i c
  unfold sh at z
  rwa [inst_ren_succ,inst_ren_succ] at z

theorem necessary (ax : P.ax e e) (rule : P.rule e e e) (ep : EP P) : AllMaps P e := by
  intro Γ Δ I a σ b T i _ c w d
  obtain ⟨_,_,v,_,p⟩ := sorted ax rule i c
  exact Repair.drop (ep _ _ _ (RootSubst.ordinary d (transport v w) (convSub p σ)))

/-- If the body already had a proof, no condition on the mapped I
    and no expansion postponement are required. -/
theorem before (ax : P.ax e e) (rule : P.rule e e e)
    (i : R P Γ I (sort e)) (n : NoPi I)
    (c : CanType P (checker e I :: Γ) (probe e a)) (w : MapTo P .only Γ Δ σ)
    (d : R P (I :: Γ) b T) :
    Repair.Infer P Δ ((b.sub (lift σ)).inst (a.sub σ)) ((T.sub (lift σ)).inst (a.sub σ)) := by
  obtain ⟨_,_,v,x,p⟩ := sorted ax rule i c
  obtain ⟨_,l,g⟩ := NeutralSubst.substitute (transferPi n p) x p d v
  rw [← sub_inst,← sub_inst]
  exact ⟨_,l.sub σ,transport g w⟩

end FrontierResearch.IdentityMap
