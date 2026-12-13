import FrontierResearch.PairWitness.Calls

namespace FrontierResearch.ExtraArgument.Early
open Tm Regular
open HeadCall (CanType Recover)
open PairWitness (up Gate extend old testSort last hide box)
open Guard (changeSort)
open ContextInput (Rules checker)
open ContextStep (underOne tagged)

universe u v
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {U X A b a B L : Tm S} {e q r p : S}

def lastArg (r : S) := lam (sort r) (var 1)

private theorem remove {Z : Tm S} (a : Valid P .only Γ)
    (d : ∃ X, Red (up U) X ∧ R P (Z :: Γ) X (sort q)) :
    ∃ X, Red U X ∧ R P Γ X (sort q) := by
  obtain ⟨X,h,t⟩ := d
  have w := h.ren Nat.pred
  unfold up at w
  rw [Thin.lower] at w
  exact ⟨_,w,Thin.drop a t h⟩

/-- The last argument of the visit alone tests for a q-sorted reduct. -/
theorem demand (g : Gate P e q r) (u : R P Γ U (sort p)) :
    CanType P (U :: Γ) (lastArg r) ↔ ∃ X, Red U X ∧ R P Γ X (sort q) := by
  constructor
  · rintro ⟨_, f⟩
    obtain ⟨_,_,_,b,w⟩ := Repair.generation f
    obtain ⟨_,_,j,k,l⟩ := Pair.form w
    cases Uniqueness.view (Subject.sound j) with
    | ax ax c =>
      cases Uniqueness.sortEq c
      cases g.only ax
      cases g.force l
      exact remove (Z := U) (valid u) (remove (Z := sort r) ((valid u).extend u)
        ⟨_,Pair.varInv b (.succ .zero),k⟩)
  · rintro ⟨_, d, x⟩
    have y := Has.reduce rfl (Has.start u) (d.ren Nat.succ)
    have s := (valid y).sorts g.start
    exact ⟨_, .abs (.wk y s) (.prod s (.wk (.wk x u) s) g.left)⟩

/-- All declarations are old. The only new symbol in the subject is r. -/
def accepts (P : Spec S) (e : S) (Γ : List (Tm S)) (U : Tm S) :=
  CanType (extend P e) ((U :: Γ).map (changeSort old)) (lastArg testSort)

/-- One fixed subject. Only the final declaration has a prescribed shape.
    The premise belongs entirely to the old specification. -/
def LastTest (P : Spec S) (e : S) :=
  ∀ {Γ A b a}, R P Γ (hide e A b a) (sort e) → accepts P e Γ (hide e A b a)

theorem lastOfEP (z : Rules P e) (only : ∀ {s t}, P.rule s t e → t = e)
    (ep : EP P) : LastTest P e := by
  intro Γ A b a u
  have d := Subject.reduction (Subject.sound u) (PairWitness.root e A b a).red
  have v := Repair.exactSort (Repair.drop (ep _ _ _ d))
  obtain ⟨_,_,_,t,rule⟩ := Pair.form v
  cases only rule
  have g := PairWitness.gate z.ax (z.rule e)
  have h := PairWitness.embed e u
  have r := Guard.reduces old (PairWitness.root e A b a).red
  exact (demand g h).mpr ⟨_, r, .prod ((valid h).sorts g.base) (PairWitness.embed e t) g.other⟩

/-- The root of the input must fire at the terminal sort. Project the
    resulting old body, including its old context, out of the extension. -/
theorem recoverBody (z : Rules P e) (u : R P Γ (hide e A b a) (sort e))
    (ok : accepts P e Γ (hide e A b a)) : Recover P Γ (b.inst a) := by
  have g := PairWitness.gate z.ax (z.rule e)
  obtain ⟨_, f, y⟩ := (demand g (PairWitness.embed e u)).mp ok
  rw [PairWitness.hideMap] at f
  obtain ⟨_, d, t⟩ := PairWitness.forceBody g f y
  rw [← Guard.instanceEq] at d
  exact PairWitness.projectRecover z.ax (z.rule _) ⟨_, d, _, t⟩

/-- Even the old inputs made by the two-variable construction suffice.
    The contractum is tested in the second argument of a rigid head. -/
def SmallTest (P : Spec S) (e : S) :=
  ∀ {Γ A b a},
    R P Γ (app (app (var 0) a) (app (lam A b) a)) (sort e) →
    R P Γ (hide e A (tagged (var 0) b) a) (sort e) →
    accepts P e Γ (hide e A (tagged (var 0) b) a)

theorem restrictInput (t : LastTest P e) : SmallTest P e := fun _ u => t u

private theorem inner (z : Rules P e) (t : SmallTest P e)
    (k : R P Γ (var 0) (checker e A B))
    (d : R P (A :: Γ) b B) (w : R P Γ (pi A B) (sort p))
    (y : R P Γ a L) (l : Red A L) : Recover P Γ (b.inst a) := by
  obtain ⟨i, _, j, _⟩ := PairWitness.construction z k d w y l
  obtain ⟨_, r, _, h⟩ := recoverBody z j (t i j)
  change Red (app (app (var 0) a) (b.inst a)) _ at r
  obtain ⟨_, _, rfl, _, u⟩ := ContextForce.rigid r
  obtain ⟨_, _, _, g, _⟩ := Pair.appInv h
  exact ⟨_, u, _, g⟩

theorem fromLast (z : Rules P e) (t : SmallTest P e) : HeadCall.Test P := by
  intro Γ A b a T d
  obtain ⟨_, _, g, y, _⟩ := Pair.appInv d
  obtain ⟨B, _, r, x, w⟩ := Repair.generation g
  obtain ⟨_, _, eq, l, _⟩ := r.pi_inv
  cases eq
  have v := ContextInput.prepare z w
  have k : R P (checker e A B :: Γ) (var 0) (checker e (up A) (underOne B)) := .start v
  have h := inner z t k (Regular.below x v) (.wk w v) (.wk y v) (l.ren Nat.succ)
  unfold up at h
  rw [← ren_inst] at h
  exact ContextForce.drop (valid w) h

theorem threeSort : EP Delay.P ↔ LastTest Delay.P () :=
  ⟨lastOfEP ⟨trivial, fun _ => trivial⟩ (fun _ => rfl),
   fun t => HeadCall.single.mpr (fromLast ⟨trivial, fun _ => trivial⟩ (restrictInput t))⟩

theorem universal : (∀ (I : Type v) (M : Spec I), EP M) ↔ LastTest Universal.Ω none := by
  rw [HeadCall.universal]
  constructor
  · intro h
    refine lastOfEP ContextForce.rules ?_ (HeadCall.fixed.mpr h)
    rintro (_|_) (_|_) x
    all_goals first | rfl | cases x
  · exact fun t => fromLast ContextForce.rules (restrictInput t)

end FrontierResearch.ExtraArgument.Early
