import FrontierResearch.DirectDemand

namespace FrontierResearch.WrappedCalls.Supply
open Tm TwinStream HeadFrame WeakHead
universe u
variable {S : Type u} {m n p f g a b A B X Y : Tm S} {σ : Nat → Tm S}

def ident (Y : Tm S) := lam Y (var 0)

/-- One head contraction, with the argument actually substituted. -/
inductive Feed : Tm S → Tm S → Tm S → Prop
  | root {A b a : Tm S} : Feed (app (lam A b) a) a (b.inst a)
  | left {f g a b : Tm S} : Feed f a g → Feed (app f b) a (app g b)

theorem Feed.step (d : Feed m a n) : Step m n := by
  induction d with
  | root => exact .root
  | left _ ih => exact .left ih

theorem argument (d : Step m n) : ∃ a, Feed m a n := by
  induction d with
  | root => exact ⟨_, .root⟩
  | left _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .left h⟩

theorem Feed.map (d : Feed m a n) (σ : Nat → Tm S) :
    Feed (m.sub σ) (a.sub σ) (n.sub σ) := by
  induction d with
  | root => rw [sub_inst]; exact .root
  | left _ ih => exact .left ih

/-- On the way to its first product, m supplies a literal identity
    at Y. Only annotations which themselves expose products count. -/
def Need (Y m : Tm S) :=
  Ready Y ∧ ∃ x z, Head m x ∧ Feed x (ident Y) z ∧ Ready z

theorem readySub (r : Ready m) (σ : Nat → Tm S) : Ready (m.sub σ) := by
  obtain ⟨_,_,h⟩ := r
  exact ⟨_,_,mapHead h σ⟩

theorem Need.sub (d : Need Y m) (σ : Nat → Tm S) : Need (Y.sub σ) (m.sub σ) := by
  obtain ⟨r,_,_,h,k,t⟩ := d
  exact ⟨readySub r σ,_,_,mapHead h σ,k.map σ,readySub t σ⟩

end FrontierResearch.WrappedCalls.Supply
