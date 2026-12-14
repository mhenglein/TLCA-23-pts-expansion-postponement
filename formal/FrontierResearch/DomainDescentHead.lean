import FrontierResearch.DomainDescentSupply

namespace FrontierResearch.DomainDescent
open Tm Regular
open NormalTelescope (prod)
open Uniqueness (view)
open ResidualCall (Source From Hit)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {p t : S} {A B C X Y T : Tm S}
  {u v a b c d f g h m n r x z : Tm S} {σ : Nat → Tm S} {i j k l : Nat} {H : Source S}

/-- A head redex, allowing only arguments and product codomains
    outside it. Store the three images including the actual. -/
inductive Head (P : Spec S) (H : Source S) : List (Tm S) → Tm S → Tm S → Prop
  | root {Γ A b a : _} : From P H Γ A b a →
      Head P H Γ (app (lam A b) a) (b.inst a)
  | left {Γ f g a : _} : Head P H Γ f g → Head P H Γ (app f a) (app g a)
  | right {Γ B C A : _} : Head P H (A :: Γ) B C → Head P H Γ (pi A B) (pi A C)

theorem Head.sub (h : Head P H Γ m n) (x : D P Γ m T) (j : MapTo P .ordinary Γ Δ σ) :
    Head P H Δ (m.sub σ) (n.sub σ) := by
  induction h generalizing Δ σ T with
  | root g => rw [sub_inst]; exact .root (g.move j)
  | left _ i =>
    cases view x with
    | app f _ _ => exact .left (i f j)
  | right _ i =>
    cases view x with
    | prod a b _ _ => exact .right (i b (extend j (transport a j)))

theorem Head.red (h : Head P H Γ m n) : Red m n := by
  induction h with
  | root => exact .beta
  | left _ i => exact .app i .refl
  | right _ i => exact .pi .refl i

theorem Head.nonLam (h : Head P H Γ m n) : m ≠ lam A b := by cases h <;> intro z <;> cases z

theorem Head.hit (h : Head P H Γ m n) : Hit P H Γ m n := by
  induction h with
  | root g => exact ⟨_, .root, g⟩
  | left _ i => exact .fn i _
  | right _ i => exact .cod i

theorem Head.change (h : Head P H Γ m n) (x : D P Γ m T) (j : MapTo P .ordinary Γ Δ var) :
    Head P H Δ m n := by simpa only [sub_id] using h.sub x j

theorem Head.project (h : Head P H Γ m n) (x : D P Γ m T) (r : Red m X) :
    Red n X ∨ ∃ Y, Red n Y ∧ Head P H Γ X Y := by
  induction h generalizing X T with
  | root g =>
    obtain ⟨_, _, l, t, d⟩ := Root.fromApp r
    obtain ⟨_, _, rfl, u, v⟩ := Root.fromLam l
    have p := (v.sub (Tm.single _)).trans (Root.arg _ t)
    rcases d with rfl | ⟨_, _, j, k⟩
    · exact .inr ⟨_, p, .root (g.red u v t)⟩
    · cases j; exact .inl (p.trans k)
  | left _ i =>
    cases view x with
    | app f _ _ =>
      obtain ⟨_, _, l, t, d⟩ := Root.fromApp r
      rcases i f l with k | ⟨_, g, c⟩
      · rcases d with rfl | ⟨_, _, rfl, p⟩
        · exact .inl (.app k t)
        · exact .inl ((Red.app k t).trans (.trans .beta p))
      · rcases d with rfl | ⟨_, _, j, _⟩
        · exact .inr ⟨_, .app g t, .left c⟩
        · exact (c.nonLam j).elim
  | right _ i =>
    cases view x with
    | prod a b _ _ =>
      obtain ⟨_, _, rfl, l, t⟩ := r.pi_inv
      rcases i b t with k | ⟨_, g, c⟩
      · exact .inl (.pi l k)
      · exact .inr ⟨_, .pi l g, .right (c.change (Subject.reduction b t)
          (VisibleArgument.lowerMap a l))⟩

end FrontierResearch.DomainDescent
