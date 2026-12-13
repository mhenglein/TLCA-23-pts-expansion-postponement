import FrontierResearch.DirectDemand

namespace FrontierResearch.WrappedCalls.Supply
open Tm TwinStream HeadFrame WeakHead
universe u
variable {S : Type u} {m n p f g a b A B X Y : Tm S} {σ : Nat → Tm S} {i j : Nat}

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

/-- Includes any two initial arguments, at arbitrary depth. -/
inductive Twice : Nat → Tm S → Prop
  | here {i : Nat} {h a : Tm S} : Twice i (app (app (var i) h) a)
  | left {i : Nat} {f a : Tm S} : Twice i f → Twice i (app f a)
  | right {i : Nat} {f a : Tm S} : Twice i a → Twice i (app f a)
  | dom {i : Nat} {A b : Tm S} : Twice i A → Twice i (pi A b)
  | cod {i : Nat} {A b : Tm S} : Twice (i+1) b → Twice i (pi A b)
  | ann {i : Nat} {A b : Tm S} : Twice i A → Twice i (lam A b)
  | body {i : Nat} {A b : Tm S} : Twice (i+1) b → Twice i (lam A b)

theorem Twice.map (d : Twice i m) (e : σ i = var j) : Twice j (m.sub σ) := by
  induction d generalizing j σ with
  | here => simp only [sub,e]; exact .here
  | left _ ih => exact .left (ih e)
  | right _ ih => exact .right (ih e)
  | dom _ ih => exact .dom (ih e)
  | cod _ ih => exact .cod (ih (σ := lift σ) (by rw [lift,e]; rfl))
  | ann _ ih => exact .ann (ih e)
  | body _ ih => exact .body (ih (σ := lift σ) (by rw [lift,e]; rfl))

/-- Inspect the receiving body while the parameter is still a variable.
    Auxiliary reductions witness a property. They are not moves. -/
def May (i : Nat) (b : Tm S) := ∃ t, Red b t ∧ Twice i t

def Quiet (σ : Nat → Tm S) (b : Tm S) := ∀ i Y, σ i = ident Y → ¬ May i b

theorem Quiet.red (h : Quiet σ m) (p : Red m n) : Quiet σ n := by
  rintro i Y e ⟨_,r,w⟩
  exact h i Y e ⟨_,p.trans r,w⟩

theorem Quiet.app (h : Quiet σ (.app f a)) : Quiet σ f ∧ Quiet σ a := by
  constructor
  · rintro i Y e ⟨_,r,w⟩
    exact h i Y e ⟨_,.app r .refl,.left w⟩
  · rintro i Y e ⟨_,r,w⟩
    exact h i Y e ⟨_,.app .refl r,.right w⟩

theorem Quiet.lam (h : Quiet σ (.lam A b)) : Quiet σ A ∧ Quiet (lift σ) b := by
  constructor
  · rintro i Y e ⟨_,r,w⟩
    exact h i Y e ⟨_,.lam r .refl,.ann w⟩
  · rintro (_|i) Y e ⟨_,r,w⟩
    · cases e
    have d := congrArg (fun t => inst t A) e
    change ((σ i).ren Nat.succ).inst A = ident (Y.inst A) at d
    rw [inst_ren_succ] at d
    exact h i _ d ⟨_,.lam .refl r,.body w⟩

theorem Quiet.pi (h : Quiet σ (.pi A b)) : Quiet σ A ∧ Quiet (lift σ) b := by
  constructor
  · rintro i Y e ⟨_,r,w⟩
    exact h i Y e ⟨_,.pi r .refl,.dom w⟩
  · rintro (_|i) Y e ⟨_,r,w⟩
    · cases e
    have d := congrArg (fun t => inst t A) e
    change ((σ i).ren Nat.succ).inst A = ident (Y.inst A) at d
    rw [inst_ren_succ] at d
    exact h i _ d ⟨_,.pi .refl r,.cod w⟩

inductive Consume : Tm S → Tm S → Tm S → Prop
  | root {A b a : Tm S} : May 0 b → Consume (app (lam A b) a) a (b.inst a)
  | left {f g a b : Tm S} : Consume f a g → Consume (app f b) a (app g b)

theorem Consume.feed (h : Consume m a n) : Feed m a n := by
  induction h with
  | root => exact .root
  | left _ ih => exact .left ih

theorem Consume.sub (h : Consume m a n) (σ : Nat → Tm S) :
    Consume (m.sub σ) (a.sub σ) (n.sub σ) := by
  induction h with
  | root d =>
    obtain ⟨_,r,w⟩ := d
    rw [sub_inst]
    exact .root ⟨_,r.sub (lift σ),w.map (σ := lift σ) rfl⟩
  | left _ ih => exact .left ih

def Active (Y m : Tm S) :=
  Ready Y ∧ ∃ x z, Head m x ∧ Consume x (ident Y) z ∧ Ready z

theorem Active.need (d : Active Y m) : Need Y m := by
  obtain ⟨r,_,_,h,k,t⟩ := d
  exact ⟨r,_,_,h,k.feed,t⟩

theorem Active.sub (d : Active Y m) (σ : Nat → Tm S) : Active (Y.sub σ) (m.sub σ) := by
  obtain ⟨r,_,_,h,k,t⟩ := d
  exact ⟨readySub r σ,_,_,mapHead h σ,k.sub σ,readySub t σ⟩

end FrontierResearch.WrappedCalls.Supply
