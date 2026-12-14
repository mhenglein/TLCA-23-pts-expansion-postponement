import FrozenMark

namespace FrontierResearch.Frozen
open Tm Regular
open NormalTelescope (applyConv)
open Uniqueness (piParts)
open ContextStep (sh)
universe u
variable {S : Type u} {P : Spec S} {G Γ Δ Z : List (Tm S)} {s t : S} {A B X Y T U V W F : Tm S}
  {u v a b c f g h n r x y z m : Tm S} {σ τ : Nat → Tm S} {i j l : Nat}
open Uniqueness (view)
open ResidualCall (Source Site call reflMap)
variable {H : Source S} {d M N : Tm S} {ρ : Nat → Nat} {p q o : S}

structure PairMap (P : Spec S) (G : List (Tm S)) (H : Source S) (Γ Δ : List (Tm S)) (σ τ : Nat → Tm S) :
    Prop where
  map : Shift P G Γ Δ σ
  hit : ∀ {i U}, Lookup (Γ ++ G) i U → Mark P G H Δ (σ i) (τ i)

theorem PairMap.up (d : PairMap P G H Γ Δ σ τ) (x : D P (Γ ++ G) A (sort s)) :
    PairMap P G H (A :: Γ) (A.sub σ :: Δ) (lift σ) (lift τ) where
  map := d.map.up (transport x d.map.ordinary)
  hit l := by
    cases l with
    | zero => exact .var
    | succ g => exact (d.hit g).wk (d.map.ordinary.vars g) (transport x d.map.ordinary)

theorem Mark.sub (r : Mark P G H Γ m n) (x : D P (Γ ++ G) m T)
    (d : PairMap P G H Γ Δ σ τ) : Mark P G H Δ (m.sub σ) (n.sub τ) := by
  induction r generalizing Δ σ τ T with
  | var => cases view x with | varAt l _ => exact d.hit l
  | sort => exact .sort
  | app _ _ i j =>
    cases view x with
    | app f a _ => exact .app (i f d) (j a d)
  | lam _ _ i j =>
    cases view x with
    | abs b p _ =>
      obtain ⟨_, a⟩ := domain p
      exact .lam (i a d) (j b (d.up a))
  | pi _ _ i j =>
    cases view x with
    | prod a b _ _ => exact .pi (i a d) (j b (d.up a))
  | beta g _ _ i j =>
    obtain ⟨_, _, a, b, u⟩ := call x
    rw [sub_inst]
    exact .beta (g.move d.map) (i b (d.up a)) (j u d)

theorem Mark.inst (r : Mark P G H (A :: Γ) b d) (t : Mark P G H Γ a c)
    (x : D P (A :: (Γ ++ G)) b T) (y : D P (Γ ++ G) a A) :
    Mark P G H Γ (b.inst a) (d.inst c) := by
  apply r.sub x (σ := single a) (τ := single c)
  refine ⟨Shift.one y, ?_⟩
  intro i U l
  cases l with
  | zero => exact t
  | succ => exact .var

theorem Mark.cross (u : Mark P G H Γ m n) (r : Par m X) (d : D P (Γ ++ G) m T) :
    ∃ Y, Mark P G H Γ X Y ∧ Red n Y := by
  induction u generalizing X T with
  | var => cases r; exact ⟨_, .var, .refl⟩
  | sort => cases r; exact ⟨_, .sort, .refl⟩
  | pi _ _ i j =>
    cases view d with
    | prod a b _ _ =>
      cases r with
      | pi l k =>
        obtain ⟨_, z, p⟩ := i l a
        obtain ⟨_, y, q⟩ := j k b
        have c := y.change (Subject.parallel b k) (Shift.lower a l.red)
        exact ⟨_, .pi z c, .pi p q⟩
  | lam _ _ i j =>
    cases view d with
    | abs b h _ =>
      obtain ⟨_, a⟩ := domain h
      cases r with
      | lam l k =>
        obtain ⟨_, z, p⟩ := i l a
        obtain ⟨_, y, q⟩ := j k b
        have c := y.change (Subject.parallel b k) (Shift.lower a l.red)
        exact ⟨_, .lam z c, .lam p q⟩
  | app _ _ i j =>
    cases view d with
    | app f a _ =>
      cases r with
      | app l k =>
        obtain ⟨_, z, p⟩ := i l f
        obtain ⟨_, y, q⟩ := j k a
        exact ⟨_, .app z y, .app p q⟩
      | beta l k =>
        obtain ⟨_, _, _, b, x⟩ := call d
        obtain ⟨_, z, p⟩ := i (.lam (.id _) l) f
        obtain ⟨_, y, q⟩ := j k a
        cases z with
        | lam _ t =>
          exact ⟨_, t.inst y (Subject.parallel b l) (Subject.parallel x k),
            (Red.app p q).trans .beta⟩
  | beta g _ _ i j =>
    obtain ⟨_, _, a, b, x⟩ := call d
    cases r with
    | app l k =>
      cases l with
      | lam h t =>
        obtain ⟨_, z, p⟩ := i t b
        obtain ⟨_, y, q⟩ := j k x
        have c := z.change (Subject.parallel b t) (Shift.lower a h.red)
        exact ⟨_, .beta (g.red h.red t.red k.red) c y, (p.sub (single _)).trans (Root.arg _ q)⟩
    | beta l k =>
      obtain ⟨_, z, p⟩ := i l b
      obtain ⟨_, y, q⟩ := j k x
      exact ⟨_, z.inst y (Subject.parallel b l) (Subject.parallel x k),
        (p.sub (single _)).trans (Root.arg _ q)⟩

theorem Mark.project (u : Mark P G H Γ m n) (r : Red m X) (d : D P (Γ ++ G) m T) :
    ∃ Y, Mark P G H Γ X Y ∧ Red n Y := by
  suffices D P (Γ ++ G) X T ∧ ∃ Y, Mark P G H Γ X Y ∧ Red n Y from this.2
  apply r.preserve (Q := fun z => D P (Γ ++ G) z T ∧ ∃ y, Mark P G H Γ z y ∧ Red n y)
    _ ⟨d, _, u, .refl⟩
  rintro _ _ ⟨x, _, g, k⟩ p
  obtain ⟨_, c, t⟩ := g.cross p x
  exact ⟨Subject.parallel x p, _, c, k.trans t⟩

end FrontierResearch.Frozen
