import FrontierResearch.PredicateHeadIdentity

namespace FrontierResearch.PredicateHead
open Tm Regular
open NormalTelescope (Rules Tel Supply wrap anywhere dummySort)
open NormalReturn (arr)
open HeadCall (CanType Recover)
open ExtraArgument.Fixed (NF)
open PredicateBinder (delay)
open ActualIdentity (ident hvar uvar useAt uLookup)
open FixedPredicate (factor)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Z : List (Tm S)} {e p q s t : S} {A Y T V W : Tm S}
  {u v a b c d f g h m n r w x y z : Tm S} {σ : Nat → Tm S} {i j k l : Nat}

theorem moveSpine (d : Supply P Z Γ σ) (k : Spines.Stuck f)
    (l : ∀ {m T}, Red f m → R P Δ m T → R P Δ g T)
    (p : Red (NormalTelescope.feed Z σ f) m) (a : R P Δ m T) :
    R P Δ (NormalTelescope.feed Z σ g) T := by
  induction Z generalizing m T σ with
  | nil => exact l p a
  | cons A Z j =>
    obtain ⟨_, _, h, u, rfl | ⟨_, _, eq, _⟩⟩ := Root.fromApp p
    · cases (d.nf 0 (Nat.zero_lt_succ _)).frozen u
      obtain ⟨_, _, t, w, q⟩ := Pair.appInv a
      exact .reduce rfl (.app (j d.older h t) w) q
    have stuck (Z : List (Tm S)) (σ : Nat → Tm S) :
        Spines.Stuck (NormalTelescope.feed Z σ f) := by
      induction Z generalizing σ with
      | nil => exact k
      | cons _ _ i => exact UpperCall.stuckApp (i _) _
    cases eq
    exact (stuck _ _ h).elim

theorem replace (r : Rules P e) (d : Supply P Z Γ σ)
    (y : R P [] Y (sort e)) (n : NF Y) (x : R P [] V (sort e))
    (j : Red V W) (p : Red W (arr Y Y))
    (a : Recover P (Γ ++ [Y]) (wrap e (useAt Z Γ σ (delay W (ident Y))))) :
    CanType P (Γ ++ [Y, V]) (wrap e (useAt Z Γ σ (hvar Γ))) := by
  have v := Tel.nil.valid.extend x
  have w := SingleChange.concat d.valid (v.extend (anywhere y v))
  have l := w.vars (SingleChange.entry x Γ Y)
  obtain ⟨_, _, _, k, u, b⟩ := ContextForce.sortedBody r.ax a
  have t := SingleChange.longer (Γ := Γ ++ [Y]) (Δ := [V]) (by simpa using w) u
  have z := SingleChange.longer (Γ := Γ ++ [Y]) (Δ := [V]) (by simpa using w) b
  rw [List.append_assoc] at t z
  have s : Spines.Stuck (app (delay W (ident Y)) (uvar Γ)) := by
    intro D c h
    exact UpperCall.varStuck _ (factor (delayedHead W Y Γ.length) h)
  have a' := moveSpine d s (fun h g => transfer n j p l (uLookup y _ _) h g) k t
  exact ⟨_, .abs (.wk a' (w.sorts r.ax)) (dummySort r z)⟩

end FrontierResearch.PredicateHead
