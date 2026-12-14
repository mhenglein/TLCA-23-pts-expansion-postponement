import ReturnMap

namespace FrontierResearch.ReturnSite
open Tm Regular
open ContextStep (sh underOne)
open HeadCall (CanType Recover)
open NormalTelescope (Rules)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e p q s : S}
  {A B T U V L a b c m n z : Tm S}
open NormalTelescope (wrap dummy dummySort)
open ResidualCall (Source Site From Fits Answer Block Failure)
open DomainDescent (Switch Edge)

variable {H : Source S}

/-- There is just one syntactic redex in the entire declaration. -/
theorem unique (d : Site H (lhs e) n) : H = slot e ∧ n = rhs e := by
  change Site H (pi (pi (pi (pi (sort e) (var 2)) (sort e))
    (app (var 0) (lam (sort e) (app (lam (var 3) (var 0)) (var 2))))) (sort e)) n at d
  repeat' first | exact ⟨rfl, rfl⟩ | cases ‹Site _ _ _›

theorem terminal (d : Site H (rhs e) n) : False := by
  change Site H (pi (pi (pi (pi (sort e) (var 2)) (sort e))
    (app (var 0) (lam (sort e) (var 2)))) (sort e)) n at d
  repeat' cases ‹Site _ _ _›

theorem alternatives (d : Red (lhs e) n) : n = lhs e ∨ n = rhs e := by
  apply Erasing.iterate (G := fun m => m = lhs e ∨ m = rhs e) _ d (.inl rfl)
  rintro _ _ r (rfl | rfl)
  · obtain ⟨_, u⟩ := DomainDescent.locate r
    exact .inr (unique u).2
  · obtain ⟨_, u⟩ := DomainDescent.locate r
    exact (terminal u).elim

theorem forced (w : Switch P (input e) (lhs e) (rhs e) (argument e) H) : H = slot e := by
  obtain ⟨_, _, _, d, t, _⟩ := w
  rcases alternatives d with rfl | rfl
  · exact (unique t).1
  · exact (terminal t).elim

theorem fixedStep (r : Rules P e) (k : Block P (input e) (lhs e) (rhs e)) :
    Failure P (mark e) ∧ Edge P (mark e) (mark e) ∧
    ∃ H, Switch P (input e) (lhs e) (rhs e) (argument e) H ∧
      ∀ J, Switch P (input e) (lhs e) (rhs e) (argument e) J → J.over (input e) = mark e :=
  ⟨repeatFailure r k, repeatEdge r k, _, repeatSwitch r k, fun _ t => by rw [forced t]; rfl⟩

end FrontierResearch.ReturnSite
