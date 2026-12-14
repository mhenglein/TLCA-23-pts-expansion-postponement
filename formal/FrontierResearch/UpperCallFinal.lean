import FrontierResearch.UpperCallLoss

namespace FrontierResearch.UpperCall
open Tm Regular
open ContextStep (sh)
open NormalTelescope (Rules anywhere system)
open HeadCall (Recover)
open Spines (Safe)
open FirstGap (Upper Lower)
open Root (Handles)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p q s : S} {A B X Y T W I G : Tm S}
  {a b c d g h n r w x y z : Tm S} {args : List (Tm S)} {k : Nat}

/-- Literal return, exact introduction, and no possible assignment
    anywhere below the bad request. There is no list after the call. -/
def Direct (P : Spec S) (e : S) :=
  ∃ Γ T b X c s, R P Γ T (sort s) ∧ Safe P (Lower P) Γ T (sort s) ∧
    R P (T :: Γ) b (sort e) ∧ R P Γ (pi T (sort e)) (sort e) ∧ R P Γ (lam X c) T ∧
    Upper P Γ (lam T b) (pi T (sort e)) ∧ Upper P Γ (lam X c) T ∧
    ∃ n, Red (b.inst (lam X c)) n ∧ ¬ Recover P Γ n

/-- The question with unrestricted assigned codomain, for comparison. -/
def Alone (P : Spec S) :=
  ∃ Γ T b B X c s, R P (T :: Γ) b B ∧ R P Γ (pi T B) (sort s) ∧ R P Γ (lam X c) T ∧
    Upper P Γ (lam T b) (pi T B) ∧ Upper P Γ (lam X c) T ∧
    ¬ Handles P Γ (b.inst (lam X c)) (B.inst (lam X c))

theorem direct (r : Rules P e) (h : Witness P e) : Direct P e := by
  obtain ⟨Γ, s, A, B, X, b, Y, c, args, W, d⟩ := h
  obtain ⟨_, w⟩ := d.sorted
  have v := weaken (piSort r w)
  have x := v.only d.prod
  refine ⟨tag e W :: Γ, sh (pi A B), body 0 (((lam Y c) :: args).map sh),
    sh X, b.ren (under Nat.succ), s, x, d.safe.move v, d.typed, piSort r x,
    v.only d.exactHead, d.upper r, FirstGap.future d.head v, ?_⟩
  change ∃ n, Red ((body _ _).inst (sh (lam X b))) n ∧ _
  rw [plugProbe]
  exact d.later r

theorem alone (h : Direct P e) : Alone P := by
  obtain ⟨_, _, _, _, _, _, _, _, b, p, a, u, v, _, g, k⟩ := h
  refine ⟨_, _, _, _, _, _, _, b, p, a, u, v, ?_⟩
  intro pass
  obtain ⟨_, _, q, _, d⟩ := pass g
  exact k ⟨_, q, _, d⟩

theorem refutes (h : Alone P) : ¬ EP P := by
  obtain ⟨_, _, _, _, _, _, _, b, p, a, _, _, fail⟩ := h
  intro ep
  exact fail (fun k => Functions.necessary ep b p a k)

structure Tests (P : Spec S) (e : S) (G : Prop) : Prop where
  exactProbe : ¬ G ↔ Witness P e
  literal : ¬ G ↔ Direct P e
  empty : ¬ G ↔ Alone P

theorem criterion (r : Rules P e) : Tests P e (EP P) := by
  have x := witness r
  have y := direct r
  have z := alone (P := P) (e := e)
  exact ⟨⟨x, refutes ∘ z ∘ y⟩, ⟨y ∘ x, refutes ∘ z⟩, ⟨z ∘ y ∘ x, refutes⟩⟩

theorem universal : Tests system none (∀ (I : Type u) (H : Spec I), EP H) := by
  have q : (∀ (I : Type u) (H : Spec I), EP H) ↔ EP system := by
    exact ⟨fun h => HeadCall.universal.{0}.mpr (HeadCall.universal.{u}.mp h) _ _,
      fun h => HeadCall.universal.mpr (NormalTelescope.pullBack (HeadCall.forget (HeadCall.necessary h)))⟩
  rw [q]
  exact criterion NormalTelescope.rules

theorem single : Tests Delay.P () (EP Delay.P) := criterion NormalTelescope.starRules

end FrontierResearch.UpperCall
