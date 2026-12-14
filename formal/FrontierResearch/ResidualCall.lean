import FrontierResearch.DependentReadHandles

namespace FrontierResearch.ResidualCall
open Tm Regular
open Uniqueness (view piParts)
open DependentRead (maps)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {p t : S} {A B X T U : Tm S}
  {u v a b c d g h n r x y z : Tm S} {σ δ : Nat → Tm S} {i j k l : Nat}

/-- The redex in its own local context. -/
structure Source (S : Type u) where
  ctx : List (Tm S)
  ann : Tm S
  body : Tm S
  arg : Tm S

def Source.term (r : Source S) := app (lam r.ann r.body) r.arg

variable {H : Source S}

/-- Reductions of the three images may diverge. The substitution and
    the originating redex, including its local context, must agree. -/
def From (P : Spec S) (H : Source S) (Γ : List (Tm S)) (A b a : Tm S) :=
  ∃ σ, MapTo P .ordinary H.ctx Γ σ ∧ Red (H.ann.sub σ) A ∧
    Red (H.body.sub (lift σ)) b ∧ Red (H.arg.sub σ) a

theorem reflMap (v : Valid P .ordinary Γ) : MapTo P .ordinary Γ Γ var := by
  refine ⟨v, ?_⟩
  intro i U l
  rw [sub_id]
  exact v.vars l

theorem From.start (v : Valid P .ordinary Γ) :
    From P ⟨Γ,A,b,a⟩ Γ A b a := by
  have h : lift (var : Nat → Tm S) = var := by funext i; cases i <;> rfl
  refine ⟨_, reflMap v, ?_⟩
  simp only [h, sub_id]
  exact ⟨.refl, .refl, .refl⟩

theorem From.move (h : From P H Γ A b a) (j : MapTo P .ordinary Γ Δ δ) :
    From P H Δ (A.sub δ) (b.sub (lift δ)) (a.sub δ) := by
  obtain ⟨σ, k, x, y, z⟩ := h
  have g : (fun i => (lift σ i).sub (lift δ)) = lift (fun i => (σ i).sub δ) := by
    funext i
    cases i with
    | zero => rfl
    | succ n => exact sub_ren_succ (σ n) δ
  refine ⟨_, maps k j, ?_, ?_, ?_⟩
  · rw [← sub_sub]; exact x.sub _
  · rw [← g, ← sub_sub]; exact y.sub _
  · rw [← sub_sub]; exact z.sub _

theorem From.change (h : From P H Γ A b a) (j : MapTo P .ordinary Γ Δ var) :
    From P H Δ A b a := by
  have k : lift (var : Nat → Tm S) = var := by funext i; cases i <;> rfl
  simpa only [k, sub_id] using h.move j

theorem From.red (h : From P H Γ A b a) (r : Red A X) (t : Red b d) (u : Red a c) :
    From P H Γ X d c := by
  obtain ⟨_, k, x, y, z⟩ := h
  exact ⟨_, k, x.trans r, y.trans t, z.trans u⟩

theorem call (h : D P Γ (app (lam A b) a) T) :
    ∃ p B, D P Γ A (sort p) ∧ D P (A :: Γ) b B ∧ D P Γ a A := by
  cases view h with
  | app x y _ =>
    cases view x with
    | abs z t g =>
      obtain ⟨_, k⟩ := domain t
      exact ⟨_, _, k, z, .conv rfl y k (piParts g).1.symm⟩

end FrontierResearch.ResidualCall
