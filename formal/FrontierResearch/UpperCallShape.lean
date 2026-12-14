import FrontierResearch.UpperCallFront

namespace FrontierResearch.UpperCall
open Tm Regular
open ContextStep (sh)
open Spines (feed feedRed)
open ExtraArgument.Fixed (NF)
universe u
variable {S : Type u} {p q t : S} {L : Tm S} {a b d f g h m n r x : Tm S}
  {args rest : List (Tm S)} {ρ : Nat → Nat} {i k l : Nat}

theorem pull (d : Red (m.ren ρ) n) : ∃ g, Red m g ∧ n = g.ren ρ := by
  apply Red.preserve d (Q := fun x => ∃ g, Red m g ∧ x = g.ren ρ) _ ⟨_, .refl, rfl⟩
  rintro _ _ ⟨_, r, rfl⟩ p
  obtain ⟨_, k, eq⟩ := Subject.pull _ _ p
  exact ⟨_, r.trans k.red, eq⟩

theorem stuckApp (h : Spines.Stuck f) (a : Tm S) : Spines.Stuck (app f a) := by
  intro L b d
  obtain ⟨_, _, q, _, x | ⟨_, _, rfl, _⟩⟩ := Root.fromApp d
  · cases x
  exact h q

inductive Moves : List (Tm S) → List (Tm S) → Prop where
  | nil : Moves [] []
  | cons {a b : Tm S} {xs ys} : Red a b → Moves xs ys → Moves (a :: xs) (b :: ys)

theorem peel (h : Spines.Stuck f) (d : Red (feed f (args.map (·.ren ρ))) m) :
    ∃ g rest, Red f g ∧ Moves args rest ∧ m = feed g (rest.map (·.ren ρ)) := by
  induction args generalizing f with
  | nil => exact ⟨_, [], d, .nil, rfl⟩
  | cons a _ i =>
    obtain ⟨_, rest, k, p, rfl⟩ := i (stuckApp h (a.ren ρ)) d
    obtain ⟨_, _, q, l, rfl | ⟨_, _, rfl, _⟩⟩ := Root.fromApp k
    · obtain ⟨b, t, rfl⟩ := pull l
      exact ⟨_, b :: rest, q, .cons t p, rfl⟩
    exact (h q).elim

theorem bodyRed (d : Red (body 0 (args.map sh)) m) :
    ∃ rest, Moves args rest ∧ m = body 0 (rest.map sh) := by
  obtain ⟨_, rfl, k⟩ := ContextForce.spine (a := feed (var 0) ((args.map sh).map sh)) d
  simp only [List.map_map, Function.comp_def, sh, ren_ren] at k
  obtain ⟨_, rest, q, p, rfl⟩ := peel (varStuck 0) k
  cases NF.var.frozen q
  exact ⟨_, p, by simp only [body, List.map_map, Function.comp_def, sh, ren_ren]⟩

theorem feedDown (h : Moves args rest) (f : Tm S) :
    Red (feed f args) (feed f rest) := by
  induction h generalizing f with
  | nil => exact .refl
  | cons r _ i => exact (feedRed (.app .refl r) _).trans (i _)

end FrontierResearch.UpperCall
