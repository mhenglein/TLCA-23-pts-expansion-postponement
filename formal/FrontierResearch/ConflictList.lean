import FrontierResearch.Barrier

namespace FrontierResearch.ConflictList
open Tm Regular Uniqueness Alternating Interval RuleRoute Barrier RuleColour
universe u
variable {S : Type u} {P : Spec S} {I : Bounds P} {Γ Δ : List (Tm S)}
  {s p q : S} {m n T U X Y A E a : Tm S} {σ : Nat → Tm S} {d : Bool}

/-- As in the two-colour comparison, remember a corresponding subject
    under each product. The annotation's typing now matters when we
    substitute in a statement about lists. -/
private inductive Shape (I : Bounds P) (s : S) :
    List (Tm S) → Tm S → Tm S → Tm S → Prop where
  | same {Γ : List (Tm S)} {m T U : Tm S} : Conv T U → Shape I s Γ m T U
  | last {Γ : List (Tm S)} {m T U : Tm S} {p q : S} :
      (∀ ⦃d⦄, Path P s p d → Path P s q (!d) → Clear I Γ m) →
      Conv (sort p) T → Conv (sort q) U → Shape I s Γ m T U
  | more {Γ : List (Tm S)} {m A b X Y T U : Tm S} {r : S} :
      Red m (lam A b) → D P Γ A (sort r) → Shape I s (A :: Γ) b X Y →
      Conv (pi A X) T → Conv (pi A Y) U → Shape I s Γ m T U

private theorem Shape.move (h : Shape I s Γ n T U) (r : Red m n) (l : Conv T X)
    (k : Conv U Y) : Shape I s Γ m X Y := by
  cases h with
  | same c => exact .same (l.symm.trans (c.trans k))
  | last f a b => exact .last (fun _ v w => (f v w).change (.red r)) (a.trans l) (b.trans k)
  | more d u i a b => exact .more (r.trans d) u i (a.trans l) (b.trans k)

private theorem Shape.sub (h : Shape I s Γ m T U) (e : MapTo P .ordinary Γ Δ σ) :
    Shape I s Δ (m.sub σ) (T.sub σ) (U.sub σ) := by
  induction h generalizing Δ σ with
  | same q => exact .same (convSub q _)
  | last f a b => exact .last (fun _ l k => (f l k).sub e) (convSub a _) (convSub b _)
  | more d u _ l k j =>
    have a := transport u e
    exact .more (d.sub σ) a (j (extend e a)) (convSub l _) (convSub k _)

private theorem apart (c : Conv (sort p) (pi A E)) : False := by
  obtain ⟨_, h, j⟩ := c.join
  obtain ⟨_, _, rfl, _⟩ := j.pi_inv
  cases h.fromSort

private theorem Shape.call (h : Shape I s Γ m (pi A E) (pi X Y)) (g : D P Γ a A) :
    Shape I s Γ (app m a) (E.inst a) (Y.inst a) := by
  cases h with
  | same q => exact .same (convSub (piParts q).2 (single a))
  | last _ l _ => exact (apart l).elim
  | more d u j l r =>
    have z := one (.conv rfl g u (piParts l).1.symm)
    exact (j.sub z).move ((Red.app d .refl).trans .beta)
      (convSub (piParts l).2 _) (convSub (piParts r).2 _)

/-- The equality case is essential. Two routes to the very same sort
    can disagree below the chosen component, even at a variable. -/
private theorem Shape.stop (h : Shape I s Γ m (sort p) (sort q))
    (ok : ¬ Path P s s true) (min : Bottom P (Live I) s) (g : D P Γ m (sort p))
    (l : Path P s p d) (r : Path P s q (!d)) : Clear I Γ m := by
  cases h with
  | same e =>
    cases sortEq e
    exact dead g (fun _ k => noLiveAt ok min l r k)
  | last f x y => cases sortEq x; cases sortEq y; exact f l r
  | more _ _ _ a _ => exact (apart a.symm).elim

private theorem compare (ok : ¬ Path P s s true) (min : Bottom P (Live I) s) (t : Tight I)
    (g : D P Γ m T) (h : D P Γ m U) : Shape I s Γ m T U := by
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
      | ax _ y => exact .last (fun _ _ _ => leaf _) x y
  | pi _ _ i j =>
    cases view g with
    | prod a b u x =>
      cases view h with
      | prod k m v y =>
        refine .last ?_ x y
        intro d l r
        apply product t a
        · exact (i a k).stop ok min a (.dom l u) (.dom r v)
        · exact (j b m).stop ok min b (.cod l u) (.cod r v)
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

/-- The two ordinary representatives may be different terms.
    Only parities at a gap are required to agree. -/
theorem conflictAt {x : Node S} (ok : ¬ Path P s s true) (min : Bottom P (Live I) s)
    (t : Tight I) (z : Gap I x)
    (a : AtSort P x.ctx x.type p) (b : AtSort P x.ctx x.type q)
    (l : Path P s p d) (r : Path P s q (!d)) : False := by
  obtain ⟨_, c, u⟩ := a
  obtain ⟨_, f, v⟩ := b
  obtain ⟨_, j, k⟩ := (c.symm.trans f).join
  have g := Subject.reduction u j
  have h := compare ok min t g (Subject.reduction v k)
  exact z.2 (lower t z.1 ((h.stop ok min g l r).change (c.trans (.red j))))

theorem conflict {x : Node S} (ok : Signed P) (min : Bottom P (Live I) s)
    (t : Tight I) (z : Gap I x)
    (a : AtSort P x.ctx x.type p) (b : AtSort P x.ctx x.type q)
    (l : Path P s p d) (r : Path P s q (!d)) : False :=
  conflictAt (ok s) min t z a b l r

end FrontierResearch.ConflictList
