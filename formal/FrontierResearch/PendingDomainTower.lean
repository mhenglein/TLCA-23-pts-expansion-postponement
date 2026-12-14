import FrontierResearch.PendingDomainEnter

namespace FrontierResearch.PendingDomain
open Tm Regular
open RigidPrefix (Rigid Accept Fits)
universe u
variable {S : Type u} {P : Spec S} {e p s t : S} {A B Y V : Tm S}
  {u v a b d f g h m n r x : Tm S} {i j k l : Nat} {Q : Nat → Tm S → Prop}

def Open (P : Spec S) (k : Nat) (A : Tm S) :=
  ¬ Rigid k A ∧ ¬ Accept P k A

def Pending (P : Spec S) : Nat → Nat → Tm S → Prop
  | 0 => fun _ _ => True
  | i+1 => Find (fun k A => Rigid k A ∧ ¬ Accept P k A ∧ Pending P i k A)

theorem openLift (P : Spec S) : Preserved (Find (Open P)) :=
  Find.preserved fun h u => ⟨fun d => u.1 (h.reflect d), h.reject u.2⟩

theorem pendingLift (P : Spec S) (i : Nat) : Preserved (Pending P i) := by
  induction i with
  | zero => intro _ _ _ _ _ _ _; trivial
  | succ i ih =>
    rw [Pending]
    exact Find.preserved fun h v =>
      ⟨rigid v.1 h.forward, h.reject v.2.1, ih h v.2.2⟩

def Reaches (P : Spec S) (m : Tm S) (Q : Nat → Tm S → Prop) :=
  ∃ n, Walk P 0 m n ∧ Q 0 n

theorem nest (x : Red A V) (h : ¬ Fits P 0 A V) (i : Nat) :
    Reaches P A (Find (Open P)) ∨ Reaches P A (Pending P i) := by
  induction i generalizing A V with
  | zero => exact .inr ⟨_, .id, trivial⟩
  | succ i ih =>
    obtain ⟨m, n, H, a, s, _, _, u⟩ := first x h
    by_cases r : Rigid (0+H.ctx.length) H.ann
    · obtain ⟨B, e⟩ := r
      change H.ann = up _ B at e
      rw [e] at u
      obtain ⟨_, l, j⟩ := expose u
      rcases ih l j with ⟨Y, p, d⟩ | ⟨Y, p, d⟩
      · have g := p.raised (0+H.ctx.length)
        rw [← e] at g
        obtain ⟨_, v, f⟩ := innerSite s g (raised (openLift P) d _)
        exact .inl ⟨_, a.trans v, f⟩
      · have g := p.raised (0+H.ctx.length)
        have b : ¬ Accept P (0+H.ctx.length) (up (0+H.ctx.length) Y) :=
          fun t => u (acceptBefore g t)
        rw [← e] at g
        obtain ⟨_, v, f⟩ := root (Q := fun k A =>
          Rigid k A ∧ ¬ Accept P k A ∧ Pending P i k A) s g
          ⟨⟨_, rfl⟩, b, raised (pendingLift P i) d _⟩
        exact .inr ⟨_, a.trans v, f⟩
    · obtain ⟨_, v, f⟩ := root (Q := Open P) s (k := 0) .id ⟨r, u⟩
      exact .inl ⟨_, a.trans v, f⟩

theorem dichotomy (x : Red A V) (h : ¬ Fits P 0 A V) :
    Reaches P A (Find (Open P)) ∨ ∀ i, Reaches P A (Pending P i) := by
  by_cases t : Reaches P A (Find (Open P))
  · exact .inl t
  exact .inr fun i => (nest x h i).resolve_left t

end FrontierResearch.PendingDomain
