import FrontierResearch.BlockedCalls.Loss

namespace FrontierResearch.BlockedCalls
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B D₀ E T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S} {i j : Nat}
open WrappedCalls.Projection WrappedCalls.Descent

/-- A finite set of starting places in m. In addition to subterms,
    allow the open codomain of the first product of a lambda's domain. -/
def Place (X m : Tm S) : Prop :=
  X = m ∨ match m with
  | var _ | sort _ => False
  | app f a | pi f a => Place X f ∨ Place X a
  | lam L b => Place X L ∨ Place X b ∨ ∃ D, Head L (pi D X)

private theorem selfPlace (m : Tm S) : Place m m := by cases m <;> exact .inl rfl

private theorem extract (g : Covered m) (h : Head m (pi A B)) : Book (pi A B) := by
  obtain ⟨_,_,k,d⟩ := g
  rw [same h k rfl rfl]
  exact d

/-- In some context, possibly below a binder. -/
def Local (P : Spec S) (m : Tm S) :=
  ∃ Δ T, D P Δ m T ∧ Fails m

private theorem places (g : D P Γ m T) (p : ∀ x, Place x m → ¬ Local P x) :
    Book m ∧ (Ready m → Covered m) := by
  induction m generalizing Γ T with
  | var =>
    refine ⟨.var,fun r => Classical.byContradiction ?_⟩
    exact fun bad => p _ (.inl rfl) ⟨_,_,g,.var,r,bad⟩
  | sort =>
    refine ⟨.sort,fun r => Classical.byContradiction ?_⟩
    exact fun bad => p _ (.inl rfl) ⟨_,_,g,.sort,r,bad⟩
  | app f a x y =>
    cases view g with
    | app j k _ =>
      have h := Book.app (x j (fun z e => p z (.inr (.inl e)))).1
        (y k (fun z e => p z (.inr (.inr e)))).1
      exact ⟨h,fun r => Classical.byContradiction fun bad => p _ (.inl rfl) ⟨_,_,g,h,r,bad⟩⟩
  | pi A B x y =>
    cases view g with
    | prod j k _ _ =>
      have h := Book.pi (x j (fun z e => p z (.inr (.inl e)))).1
        (y k (fun z e => p z (.inr (.inr e)))).1
      exact ⟨h,fun _ => ⟨_,_,.nil,h⟩⟩
  | lam L b x y =>
    cases view g with
    | abs t z _ =>
      obtain ⟨_,l⟩ := domain z
      have left := x l (fun z e => p z (.inr (.inl e)))
      have right := y t (fun z e => p z (.inr (.inr (.inl e))))
      have body : ∀ {i Y}, Wrap i b Y → Book Y ∧ Place Y b := by
        intro i Y h
        have aux : ∀ {i Y m}, Wrap (S := S) i m Y → Book m → Book Y ∧ Place Y m := by
          intro i Y m u
          induction u with
          | here =>
            intro h; cases h with | app f _ => cases f with | app z _ => cases z with | lam v _ _ _ =>
              exact ⟨v,.inr (.inl (.inr (.inl (.inr (.inl (selfPlace _))))))⟩
          | left _ ih => intro h; cases h with | app a _ => exact (ih a).imp_right fun e => .inr (.inl e)
          | right _ ih => intro h; cases h with | app _ a => exact (ih a).imp_right fun e => .inr (.inr e)
          | ann _ ih => intro h; cases h with | lam a _ _ _ => exact (ih a).imp_right fun e => .inr (.inl e)
          | body _ ih => intro h; cases h with | lam _ a _ _ => exact (ih a).imp_right fun e => .inr (.inr (.inl e))
          | dom _ ih => intro h; cases h with | pi a _ => exact (ih a).imp_right fun e => .inr (.inl e)
          | cod _ ih => intro h; cases h with | pi _ a => exact (ih a).imp_right fun e => .inr (.inr e)
        exact aux h right.1
      have h : Book (lam L b) := by
        refine .lam left.1 right.1 ?_ ?_
        · intro X w A B k
          cases w with
          | direct => exact extract (left.2 ⟨_,_,k⟩) k
          | wrap u =>
            obtain ⟨_,_,v⟩ := u.typed t
            obtain ⟨s,j⟩ := body u
            apply Classical.byContradiction
            intro bad
            exact p _ (.inr (.inr (.inl j))) ⟨_,_,v,s,⟨_,_,k⟩,fun c => bad (extract c k)⟩
        · intro _ D E k A B r
          have h := extract (left.2 ⟨_,_,k⟩) k
          obtain ⟨_,v⟩ := codomain (Subject.reduction l k.red)
          cases h with
          | pi _ q =>
            apply Classical.byContradiction
            intro bad
            exact p _ (.inr (.inr (.inr ⟨_,k⟩)))
              ⟨_,_,v,q,⟨_,_,r⟩,fun c => bad (extract c r)⟩
      exact ⟨h,fun r => Classical.byContradiction fun bad => p _ (.inl rfl) ⟨_,_,g,h,r,bad⟩⟩

theorem fromProject (g : D P Γ m T) (h : ¬ Acc Project m) :
    ∃ x, Place x m ∧ Local P x := by
  apply Classical.byContradiction
  intro no
  have k := places g (fun x e w => no ⟨x,e,w⟩)
  apply h
  constructor
  rintro z ⟨_,_,j,r⟩
  exact (extract (k.2 ⟨_,_,j⟩) j).report r

/-- Even ONE blocked step requires an infinite sequence of losses,
    possibly from a different place in the supplied annotation. -/
theorem fromBlocked (g : D P Γ m T) (h : Blocked Y m) :
    ∃ Δ U, ∃ W : Nat → Tm S, Place (W 0) Y ∧ D P Δ (W 0) U ∧ Fails (W 0) ∧
      ∀ i : Nat, Loss P Δ (W (i+1)) (W i) := by
  obtain ⟨_,_,_,_,d⟩ := Chain.sorted g h.1.need
  obtain ⟨_,p,_,_,t,f⟩ := fromProject d h.2
  obtain ⟨W,e,k⟩ := infiniteLoss t f
  exact ⟨_,_,W,by rwa [e],by rwa [e],by rwa [e],k⟩

end FrontierResearch.BlockedCalls
