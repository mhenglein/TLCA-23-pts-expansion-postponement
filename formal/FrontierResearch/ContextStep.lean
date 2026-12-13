import FrontierResearch.RootSubst
import FrontierResearch.Erasing

namespace FrontierResearch.ContextStep
open Tm Regular HeadCall
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {W X m T A B b : Tm S} {p q : S}

abbrev sh (m : Tm S) := m.ren Nat.succ
abbrev underOne (b : Tm S) := b.ren (under Nat.succ)

/-- In the extended context the new z has index zero. -/
def tagged (h b : Tm S) := app (app (sh h) (var 0)) b
def former (A h f : Tm S) := pi A (tagged h (app (sh f) (var 0)))
def latter (A h b : Tm S) := pi A (tagged h b)

def before (A b : Tm S) := former A (var 0) (lam A b)
def after (A b : Tm S) := latter A (var 0) b
def subject (s : S) (a : Tm S) := lam (sort s) (sh (app (var 0) (sh a)))

theorem cancel (b : Tm S) : (underOne b).inst (var 0) = b := by
  unfold underOne inst
  rw [sub_ren]
  have e : (fun i => single (var 0 : Tm S) (under Nat.succ i)) = var := by
    funext i; cases i <;> rfl
  rw [e, sub_id]

theorem one (A b : Tm S) : Erasing.One (before A b) (after A b) := by
  have u := Erasing.One.beta (A := sh A) (b := underOne b) (a := var 0)
  rw [cancel] at u
  exact .cod (.arg u)

/-- x:A may be unused, and the two sorts may differ. -/
def Move (P : Spec S) :=
  ∀ {Γ W X m T p q}, R P Γ W (sort p) → R P Γ X (sort q) → Red W X →
    R P (W :: Γ) m T → Recover P (X :: Γ) m

/-- Only the newest declaration changes by one compatible contraction. -/
def Single (P : Spec S) :=
  ∀ {Γ W X m T p}, R P Γ W (sort p) → R P Γ X (sort p) → Erasing.One W X →
    R P (W :: Γ) m T → Recover P (X :: Γ) m

/-- In a context ending in h, change the declaration of g from
    Πz:A. h z ((λx:A.b) z) to Πz:A. h z b[z/x].
    Keep only λd:s.g a as the subject and allow any typed reduct. -/
def Test (P : Spec S) (s : S) :=
  ∀ {Γ A b a T}, R P Γ (before A b) (sort s) → R P Γ (after A b) (sort s) →
    R P (before A b :: Γ) (subject s a) T → Recover P (after A b :: Γ) (subject s a)

theorem unchanged (ep : EP P) (d : R P (W :: Γ) m T) (x : R P Γ X (sort q))
    (r : Red W X) : Final P (X :: Γ) m T :=
  ep _ _ _ (Subject.narrow (.cons .same r x) (Subject.sound d))

theorem necessary (ep : EP P) : Move P := by
  intro Γ W X m T p q _ x r d
  obtain ⟨_, _, k⟩ := Repair.drop (unchanged ep d x r)
  exact ⟨_, .refl, _, k⟩

theorem single (h : Move P) : Single P :=
  fun {_ _ _ _ _ _} w x r d => h w x r.red d

theorem test (s : S) (h : Single P) : Test P s :=
  fun {_ _ _ _ _} w x d => h w x (one _ _) d

end FrontierResearch.ContextStep
