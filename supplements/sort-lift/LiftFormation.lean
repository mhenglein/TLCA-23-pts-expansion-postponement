import LiftEdge

namespace FrontierResearch.SortLift
open Tm Regular Uniqueness SortPaths LambdaInput
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {m n T U A B E X Y a : Tm S} {p q s t i j k l : S} {σ τ : Nat → Tm S}

theorem over (e : MapTo P .ordinary Γ Δ σ) (d : D P Γ A (sort s))
    (r : Red (A.sub σ) X) (x : R P Δ X (sort t)) :
    MapTo P .ordinary (A :: Γ) (X :: Δ) (lift σ) := by
  have y := Subject.sound x
  refine ⟨e.valid.extend y, ?_⟩
  intro z U b
  cases b with
  | zero =>
    rw [sub_ren_succ]
    exact .conv rfl (.start y) (.wk (transport d e) y) (.symm (.red (r.ren _)))
  | succ w =>
    rw [sub_ren_succ]
    exact .wk (e.vars w) y

theorem sides (e : MapTo P .ordinary Γ Δ σ) (d : D P Γ A (sort s))
    (f : D P (A :: Γ) B (sort t))
    (x : Stays P Δ (A.sub σ) i)
    (y : Under P Δ (A.sub σ) (B.sub (lift σ)) j) :
    Joint P i s ∧ Joint P j t := by
  obtain ⟨_, r, u⟩ := x .refl
  exact ⟨x.joint (transport d e), (y r u).joint (transport f (over e d r u))⟩

/-- For an unchanged input use the existing comparison of the child.
    For a changed one record a new loss at that input. -/
theorem formation {a b : S} (u : P.rule a b p) (v : P.rule k l q)
    (d : D P Γ A (sort a)) (f : D P (A :: Γ) B (sort b))
    (d' : D P Γ A (sort k)) (f' : D P (A :: Γ) B (sort l))
    (left : Via P Γ A a k) (right : Via P (A :: Γ) B b l) :
    Via P Γ (pi A B) p q := by
  by_cases eq : p = q
  · cases eq; exact same
  intro fin Δ σ e h bad
  change Stays _ _ (pi (A.sub σ) (B.sub (lift σ))) _ at h
  obtain ⟨i, j, r, x, y⟩ := decompose fin h
  obtain ⟨ia, jb⟩ := sides e d f x y
  obtain ⟨ik, jl⟩ := sides e d' f' x y
  have g : Fork P p q a b i j k l :=
    ⟨eq, u, r, v, fun z => bad (assemble z x y), joint d d' (.red .refl),
      joint f f' (.red .refl), ik, jl, ia, jb⟩
  by_cases first : Stays P Δ (A.sub σ) k
  · apply Classical.byContradiction
    intro no
    apply bad
    refine assemble v first ?_
    intro X t z w
    have m := over e d z w
    have b' := y z w
    apply Classical.byContradiction
    intro lost
    have gap : Loss P (j,l) := ⟨_, _, b', transport f' m, lost⟩
    apply no
    by_cases alt : j = b
    · subst j
      exact .step gap (.right g gap.ne False.elim) (right fin m b' lost)
    · exact .last gap (.right g gap.ne (fun _ => alt))
  · have gap : Loss P (i,k) := ⟨_, _, x, transport d' e, first⟩
    by_cases alt : i = a
    · subst i
      exact .step gap (.left g gap.ne False.elim) (left fin e x first)
    · exact .last gap (.left g gap.ne (fun _ => alt))

end FrontierResearch.SortLift
