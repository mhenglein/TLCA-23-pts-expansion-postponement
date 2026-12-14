import LiftFormation

namespace FrontierResearch.SortLift
open Tm Regular Uniqueness SortPaths LambdaInput
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {m n T U A B E X Y a : Tm S} {p q s t i j k l : S} {σ τ : Nat → Tm S}

/-- Adapted from PairedSort. Store a body comparison *before*
    instantiation. The recursion never restarts on a contractum. -/
private inductive Shape (P : Spec S) :
    List (Tm S) → Tm S → Tm S → Tm S → Prop where
  | same {Γ : List (Tm S)} {m T U : Tm S} : Conv T U → Shape P Γ m T U
  | last {Γ : List (Tm S)} {m T U : Tm S} {p q : S} :
      Via P Γ m p q →
      Conv (sort p) T → Conv (sort q) U → Shape P Γ m T U
  | more {Γ : List (Tm S)} {m A b X Y T U : Tm S} {r : S} :
      Red m (lam A b) → D P Γ A (sort r) → Shape P (A :: Γ) b X Y →
      Conv (pi A X) T → Conv (pi A Y) U → Shape P Γ m T U

private theorem Shape.move (h : Shape P Γ n T U) (r : Red m n) (l : Conv T X)
    (k : Conv U Y) : Shape P Γ m X Y := by
  cases h with
  | same c => exact .same (l.symm.trans (c.trans k))
  | last f a b => exact .last (f.prefix r) (a.trans l) (b.trans k)
  | more d u i a b => exact .more (r.trans d) u i (a.trans l) (b.trans k)

private theorem Shape.sub (h : Shape P Γ m T U) (e : MapTo P .ordinary Γ Δ σ) :
    Shape P Δ (m.sub σ) (T.sub σ) (U.sub σ) := by
  induction h generalizing Δ σ with
  | same q => exact .same (convSub q _)
  | last f a b => exact .last (f.sub e) (convSub a _) (convSub b _)
  | more d u _ l k j =>
    have a := transport u e
    exact .more (d.sub σ) a (j (extend e a)) (convSub l _) (convSub k _)

private theorem apart (c : Conv (sort p) (pi A E)) : False := by
  obtain ⟨_, h, j⟩ := c.join
  obtain ⟨_, _, rfl, _⟩ := j.pi_inv
  cases h.fromSort

private theorem Shape.call (h : Shape P Γ m (pi A E) (pi X Y)) (g : D P Γ a A) :
    Shape P Γ (app m a) (E.inst a) (Y.inst a) := by
  cases h with
  | same q => exact .same (convSub (piParts q).2 (single a))
  | last _ l _ => exact (apart l).elim
  | more d u j l r =>
    have z := Barrier.one (.conv rfl g u (piParts l).1.symm)
    exact (j.sub z).move ((Red.app d .refl).trans .beta)
      (convSub (piParts l).2 _) (convSub (piParts r).2 _)

private theorem Shape.stop (h : Shape P Γ m (sort p) (sort q)) : Via P Γ m p q := by
  cases h with
  | same e => cases sortEq e; exact SortLift.same
  | last f x y => cases sortEq x; cases sortEq y; exact f
  | more _ _ _ a _ => exact (apart a.symm).elim

private theorem compare (g : D P Γ m T) (h : D P Γ m U) : Shape P Γ m T U := by
  induction m generalizing Γ T U with
  | var =>
    cases view g with
    | varAt a x =>
      cases view h with
      | varAt b y => cases lookupEq a b; exact .same (x.symm.trans y)
  | sort =>
    cases view g with
    | ax _ x =>
      cases view h with
      | ax r y => exact .last (literal r) x y
  | pi _ _ i j =>
    cases view g with
    | prod a b u x =>
      cases view h with
      | prod k m v y =>
        exact .last (formation u v a b k m (i a k).stop (j b m).stop) x y
  | lam _ _ _ i =>
    cases view g with
    | abs b u x =>
      cases view h with
      | abs k _ y =>
        obtain ⟨_, a⟩ := domain u
        exact .more .refl a (i b k) x y
  | app _ _ i _ =>
    cases view g with
    | app b a x =>
      cases view h with
      | app k _ y => exact ((i b k).call a).move .refl x y

theorem via (g : D P Γ m (sort p)) (h : D P Γ m (sort q)) : Via P Γ m p q :=
  (compare g h).stop

/-- A discrepancy has a finite path to a genuine change of premise.
    The last pair on the path is itself a discrepancy. -/
theorem escape (fin : FiniteInputs P) {v : S × S} (z : Loss P v) : Exit P v := by
  rcases v with ⟨p, q⟩
  obtain ⟨Γ, m, x, h, bad⟩ := z
  obtain ⟨n, r, d⟩ := x .refl
  have k := via (Subject.sound d) (Subject.reduction h r)
  have e : MapTo P .ordinary Γ Γ var := by
    refine ⟨valid h, ?_⟩
    intro i T g
    rw [sub_id]
    exact (valid h).vars g
  have w := k fin e
  rw [sub_id] at w
  exact w (Stays.red x r) (fun y => bad (y.up r))

end FrontierResearch.SortLift
