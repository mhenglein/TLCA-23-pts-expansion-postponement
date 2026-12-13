import FrontierResearch.WrappedCalls.Occurrence

namespace FrontierResearch.WrappedCalls.Projection
open Tm Supply Occurrence Demand HeadFrame TwinStream
universe u
variable {S : Type u} {m n X Y A B b T : Tm S} {σ : Nat → Tm S}

/-- Auxiliary descent follows the annotation of the identity itself
    in the wrapped case. This is not the arbitrary-Y move. -/
def Report (X : Tm S) : Tm S → Prop
  | var _ | sort _ => False
  | app f a | pi f a => Report X f ∨ Report X a
  | lam A b => Want true A b X ∨ Report X A ∨ Report X b

def Project (X m : Tm S) := ∃ A B, Head m (pi A B) ∧ Report X (pi A B)

private theorem direct {i j} (u : Uses i m) (v : σ i = var j) : Uses j (m.sub σ) := by
  induction m generalizing σ i j with
  | var | sort => cases u
  | app _ _ l r =>
    rcases u with rfl|u|u
    · exact Or.inl v
    · exact Or.inr (Or.inl (l u v))
    · exact Or.inr (Or.inr (r u v))
  | lam _ _ l r | pi _ _ l r =>
    rcases u with u|u
    · exact Or.inl (l u v)
    · exact Or.inr (r (σ := lift σ) u (by rw [lift,v]; rfl))

private theorem wrapped {i j} (w : Wrap i m Y) (v : σ i = var j) :
    ∃ τ, Wrap j (m.sub σ) (Y.sub τ) := by
  induction w generalizing j σ with
  | here => simp only [sub,v]; exact ⟨σ,.here⟩
  | left _ ih => obtain ⟨_,q⟩ := ih v; exact ⟨_,.left q⟩
  | right _ ih => obtain ⟨_,q⟩ := ih v; exact ⟨_,.right q⟩
  | dom _ ih => obtain ⟨_,q⟩ := ih v; exact ⟨_,.dom q⟩
  | ann _ ih => obtain ⟨_,q⟩ := ih v; exact ⟨_,.ann q⟩
  | cod _ ih =>
    obtain ⟨_,q⟩ := ih (σ := lift σ) (j := j+1) (by rw [lift,v]; rfl)
    exact ⟨_,.cod q⟩
  | body _ ih =>
    obtain ⟨_,q⟩ := ih (σ := lift σ) (j := j+1) (by rw [lift,v]; rfl)
    exact ⟨_,.body q⟩

theorem Report.sub (d : Report X m) (σ : Nat → Tm S) :
    ∃ τ, Report (X.sub τ) (m.sub σ) := by
  induction m generalizing σ with
  | var | sort => cases d
  | app _ _ l r =>
    rcases d with d|d
    · obtain ⟨_,p⟩ := l d σ; exact ⟨_,.inl p⟩
    · obtain ⟨_,p⟩ := r d σ; exact ⟨_,.inr p⟩
  | pi _ _ l r =>
    rcases d with d|d
    · obtain ⟨_,p⟩ := l d σ; exact ⟨_,.inl p⟩
    · obtain ⟨_,p⟩ := r d (lift σ); exact ⟨_,.inr p⟩
  | lam _ _ l r =>
    rcases d with w|d|d
    · cases w with
      | direct h => exact ⟨σ,.inl (.direct (direct (σ := lift σ) h rfl))⟩
      | wrap h =>
        obtain ⟨τ,g⟩ := wrapped (σ := lift σ) (j := 0) h rfl
        exact ⟨τ,.inl (.wrap g)⟩
    · obtain ⟨_,p⟩ := l d σ; exact ⟨_,.inr (.inl p)⟩
    · obtain ⟨_,p⟩ := r d (lift σ); exact ⟨_,.inr (.inr p)⟩

theorem reflectProject (h : Acc Project (m.sub σ)) : Acc Project m := by
  generalize e : m.sub σ = w at h
  induction h generalizing m σ with
  | intro w _ ih =>
    constructor
    rintro z ⟨_,_,p,q⟩
    subst w
    obtain ⟨τ,t⟩ := Report.sub q σ
    exact ih _ ⟨_,_,mapHead p σ,t⟩ (σ := τ) rfl

/-- Only an identity whose annotation fails the auxiliary descent
    can obstruct the transport. Independent of the supply relation. -/
def Blocked (Y m : Tm S) := Active Y m ∧ ¬ Acc Project Y

theorem Blocked.sub (g : Blocked Y m) (σ : Nat → Tm S) :
    Blocked (Y.sub σ) (m.sub σ) :=
  ⟨g.1.sub σ,fun h => g.2 (reflectProject h)⟩

theorem ofNeed (g : Acc Need m) : Acc Blocked m := by
  induction g with
  | intro m _ ih => exact Acc.intro _ (fun _ h => ih _ h.1.need)

/-- For a head path from X to Y (true), recursively check the identity
    supplies that fail Project. For arbitrary annotations (false), exclude active supplies. -/
def Clear (eq : Bool) (m : Tm S) :=
  if eq then Acc Blocked m else ∀ y, ¬ Active y m

variable {eq : Bool}

theorem reflect (d : Clear eq (m.sub σ)) : Clear eq m := by
  cases eq
  · exact fun y h => d _ (h.sub σ)
  · change Acc Blocked (m.sub σ) at d
    generalize e : m.sub σ = w at d
    induction d generalizing m with
    | intro w _ ih =>
      constructor
      intro y h
      subst w
      exact ih _ (h.sub σ) rfl

theorem ofRename {ρ τ : Nat → Nat} (r : ∀ i, τ (ρ i) = i)
    (d : Clear eq m) : Clear eq (m.ren ρ) := by
  apply reflect (σ := fun i => var (τ i))
  rw [sub_ren]
  have e : (fun i => var (S := S) (τ (ρ i))) = var := funext fun i => congrArg _ (r i)
  rwa [e, sub_id]

theorem clearPi (eq : Bool) (A B : Tm S) : Clear eq (pi A B) := by
  have no : ∀ y, ¬ Need y (pi A B) := by
    rintro _ ⟨_,_,_,h,f,_⟩
    cases h with
    | nil => cases f
    | cons s _ => cases s
  cases eq
  · exact fun y h => no y h.need
  · exact Acc.intro _ (fun y h => (no y h.1.need).elim)

end FrontierResearch.WrappedCalls.Projection
