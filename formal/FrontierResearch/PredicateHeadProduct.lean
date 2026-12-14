import FrontierResearch.PredicateHeadFrame

namespace FrontierResearch.PredicateHead
open Tm Regular
open NormalTelescope (Rules)
open SingleChange (SomeSort)
open HeadCall (Recover)
open PredicateBinder (PairData after base predicate)
universe u
variable {S : Type u} {P : Spec S} {Z : List (Tm S)} {e p t : S} {A L X Y T W I F : Tm S}
  {p₀ u v a b c d f g h r w y z : Tm S} {j k l : Nat}

/-- Two independent responses. Keep the actual from the first
    while the annotation of the function is further reduced. -/
theorem sync (h : SoundBelow P [] (predicate e X (lam A b) a)) :
    ∃ c u T, Red b c ∧ Red a u ∧ R P [base e] (c.inst u) T := by
  obtain ⟨_, _, _, _, _, l, _, t, _, v⟩ := restore (h .refl)
  obtain ⟨Z, j, y⟩ := matchDomain v
  have r : Red (predicate e X (lam A b) a) (predicate e X (lam Z b) a) :=
    .lam .refl (.app (.app .refl (.lam (l.trans j) .refl)) .refl)
  obtain ⟨_, _, _, _, _, p, g, _, _, d⟩ := restore (h r)
  obtain ⟨_, _, w, _, _⟩ := Pair.appInv d
  obtain ⟨_, _, _, f, _⟩ := Pair.appInv w
  obtain ⟨_, _, _, a', _⟩ := Repair.generation f
  exact ⟨_, _, _, g, t, instantiate a' (.reduce rfl y p)⟩

theorem specialize (r : Rules P e) (h : SoundBelow P [] (predicate e X (lam A b) a)) :
    Recover P [] ((b.inst a).inst (after e)) := by
  obtain ⟨_, _, _, g, t, v⟩ := sync h
  exact ⟨_, ((g.sub _).trans (Root.arg _ t)).sub _, _, instantiate v (PredicateBinder.both r).2⟩

theorem contract (h : Top e p₀ X F a) (j : Red F (lam A b)) :
    Red (app p₀ (after e)) ((b.inst a).inst (after e)) := by
  rw [inst, sub_inst]
  exact h.imm.red.trans ((Red.app (j.sub _) .refl).trans .beta)

theorem product (r : Rules P e) (v : PairData P e p₀ I L) (d : SoundBelow P [] p₀)
    (h : Top e p₀ X F a) (j : Red F (lam A (pi Y W))) : SomeSort P [] L := by
  have k : Red p₀ (predicate e X (lam A (pi Y W)) a) :=
    h.red.trans (.lam .refl (.app (.app .refl j) .refl))
  obtain ⟨_, t, _, z⟩ := specialize r (fun _ u => d (k.trans u))
  obtain ⟨_, _, rfl, _, _⟩ := t.pi_inv
  exact sortResult v ((contract h j).trans t) z

end FrontierResearch.PredicateHead
