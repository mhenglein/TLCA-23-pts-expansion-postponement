import FrontierResearch.BlockedCalls.Open

namespace FrontierResearch.BlockedCalls
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection

/-- No bad projection is already visible in the raw syntax. -/
def Clean (m : Tm S) := ∀ x, Report x m → Acc Project x

/-- Also check the annotation if this term itself is an identity. -/
def Input (m : Tm S) := Clean m ∧ ∀ Y, m = ident Y → Acc Project Y

def Images (σ : Nat → Tm S) := ∀ i ρ, Back ρ → Input ((σ i).ren ρ)

private theorem upImages (u : Images σ) : Images (lift σ) := by
  rintro (_|i) ρ r
  · exact ⟨(fun _ e => by cases e),fun _ e => by cases e⟩
  rw [lift,ren_ren]
  exact u _ _ (Back.comp (show Back Nat.succ from ⟨Nat.pred,fun _ => rfl⟩) r)

private theorem extension {τ} (g : Images σ) (e : Extension σ τ) : Images τ := by
  induction e with
  | same => exact g
  | up _ ih => exact ih (upImages g)

private theorem fromImage (g : Images σ) (e : FromImage σ Y) : Acc Project Y := by
  obtain ⟨i,_,ρ,h,r,rfl⟩ := e
  exact (g i ρ r).2 _ (by rw [h]; rfl)

private theorem oldOrGood (g : Images σ) (w : Report Y (m.sub σ)) :
    (∃ X τ, Images τ ∧ Report X m ∧ Y = X.sub τ) ∨ Acc Project Y := by
  induction m generalizing σ with
  | var i =>
    have d := (g i id ⟨id,fun _ => rfl⟩).1
    rw [Spines.renId] at d
    exact .inr (d Y w)
  | sort => cases w
  | app f a u v =>
    rcases w with w|w
    · exact (u g w).imp_left fun ⟨_,_,t,p,e⟩ => ⟨_,_,t,.inl p,e⟩
    · exact (v g w).imp_left fun ⟨_,_,t,p,e⟩ => ⟨_,_,t,.inr p,e⟩
  | pi A b u v =>
    rcases w with w|w
    · exact (u g w).imp_left fun ⟨_,_,t,p,e⟩ => ⟨_,_,t,.inl p,e⟩
    · exact (v (upImages g) w).imp_left fun ⟨_,_,t,p,e⟩ => ⟨_,_,t,.inr p,e⟩
  | lam A b u v =>
    rcases w with w|w|w
    · cases w with
      | direct d => exact .inl ⟨_,_,g,.inl (.direct (lifted d)),rfl⟩
      | wrap h =>
        rcases origin h with ⟨_,_,k,t,rfl,_⟩|q
        · exact .inl ⟨_,_,extension g k,.inl (.wrap t),rfl⟩
        exact .inr (fromImage g q.1)
    · exact (u g w).imp_left fun ⟨_,_,t,p,e⟩ => ⟨_,_,t,.inr (.inl p),e⟩
    · exact (v (upImages g) w).imp_left fun ⟨_,_,t,p,e⟩ => ⟨_,_,t,.inr (.inr p),e⟩

private theorem readyChild (d : D P Γ m T) (w : Report X m) :
    Typed P X ∧ Ready X := by
  induction m generalizing Γ T with
  | var | sort => cases w
  | app _ _ u v => cases view d with | app j k _ => exact Or.elim w (u j) (v k)
  | pi _ _ u v => cases view d with | prod j k _ _ => exact Or.elim w (u j) (v k)
  | lam L b u v =>
    cases view d with
    | abs j k _ =>
      obtain ⟨_,t⟩ := domain k
      rcases w with w|w|w
      · exact ⟨w.typed d,w.ready j⟩
      · exact u t w
      · exact v j w

/-- A ready open term reflects failure for the actual projection,
    independently of the stronger codomain record. -/
theorem transportProject (d : D P Γ m T) (r : Ready m) (h : Acc Project m)
    (g : Images σ) : Acc Project (m.sub σ) := by
  induction h generalizing Γ T σ with
  | intro m _ ih =>
    constructor
    rintro Y ⟨_,_,k,w⟩
    obtain ⟨_,_,p⟩ := r
    rw [same k (mapHead p σ) rfl rfl] at w
    rcases oldOrGood g w with ⟨_,_,u,v,rfl⟩|a
    · obtain ⟨⟨_,_,t⟩,q⟩ := readyChild (Subject.reduction d p.red) v
      exact ih _ ⟨_,_,p,v⟩ t q u
    exact a

theorem transportClean (d : D P Γ m T) (h : Clean m) (g : Images σ) :
    Clean (m.sub σ) := by
  intro Y w
  rcases oldOrGood g w with ⟨_,_,u,v,rfl⟩|a
  · obtain ⟨⟨_,_,t⟩,q⟩ := readyChild d v
    exact transportProject t q (h _ v) u
  exact a

theorem variables (ρ : Nat → Nat) : Images (S := S) (fun i => var (ρ i)) :=
  fun _ _ _ => ⟨(fun _ h => by cases h), fun _ h => by cases h⟩

theorem Input.typedRen (d : D P Γ m T) (t : Input m) (ρ : Nat → Nat) :
    Input (m.ren ρ) := by
  refine ⟨by rw [ren_as_sub]; exact transportClean d t.1 (variables ρ),?_⟩
  intro Y e
  cases m with
  | lam X b =>
    obtain ⟨rfl,q⟩ := Tm.lam.inj e
    have k : b = var 0 := by
      cases b with
      | var i => cases i <;> cases q; rfl
      | _ => cases q
    subst b
    have j := t.2 X rfl
    cases view d with
    | abs _ f _ =>
      obtain ⟨_,w⟩ := domain f
      by_cases u : Ready X
      · rw [ren_as_sub]
        exact transportProject w u j (variables ρ)
      constructor
      rintro _ ⟨_,_,r,_⟩
      exact (u (readyRen ⟨_,_,r⟩)).elim
  | _ => cases e

theorem singleImage (d : D P Γ a T) (u : Input a) : Images (single a) := by
  rintro (_|i) ρ r
  · exact u.typedRen d ρ
  · exact ⟨(fun _ h => by cases h),fun _ h => by cases h⟩

end FrontierResearch.BlockedCalls
