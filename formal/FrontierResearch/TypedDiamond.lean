import FrontierResearch.ContextForce

/-! A one-step diamond. The bottom corner lies above every common
    reduct. The head variable distinguishes the two immediate reducts. -/
namespace FrontierResearch.TypedDiamond
open Tm Regular ContextStep
open Erasing (One Term bind e)
open Universal (Ω Code)
open HeadCall (Recover)

def Least (X Y W : Term) := ∀ {Z}, Red X Z → Red Y Z → Red W Z

structure Diamond (S X Y W : Term) : Prop where
  left : One S X
  right : One S Y
  first : One X W
  second : One Y W
  least : Least X Y W

variable {Γ : List Term} {S X Y W A b a Z : Term}

def inner (A b : Term) := tagged (var 0) (app (sh (lam A b)) (var 0))
def top (A b a : Term) := app (lam A (inner A b)) a
def left (A b a : Term) := app (lam A (tagged (var 0) b)) a
def right (A b a : Term) := app (app (var 0) a) (app (lam A b) a)
def bottom (b a : Term) := app (app (var 0) a) (b.inst a)

theorem outer (A b a : Term) : One (top A b a) (right A b a) := by
  have h := One.beta (A := A) (b := inner A b) (a := a)
  change One _ (app (app ((sh (var 0)).inst a) a) (app ((sh (lam A b)).inst a) a)) at h
  rwa [inst_ren_succ,inst_ren_succ] at h

private theorem result (b a : Term) : (tagged (var 0) b).inst a = bottom b a := by
  change app (app ((sh (var 0)).inst a) a) (b.inst a) = _
  rw [inst_ren_succ]
  rfl

/-- The right side has a rigid head. A reduct of the left which
    still admits a weak head step cannot be a common reduct. -/
theorem factor (p : Red (left A b a) Z) (q : Red (right A b a) Z) :
    Red (bottom b a) Z := by
  rw [← result]
  rcases WeakHead.project (.root (A := A) (b := tagged (var 0) b) (a := a)) p with
    l | ⟨_,k,_⟩
  · exact l
  obtain ⟨_,_,rfl,_,_⟩ := ContextForce.rigid q
  cases k with
  | left j => cases j with
    | left i => cases i

theorem raw (A b a : Term) :
    Diamond (top A b a) (left A b a) (right A b a) (bottom b a) := by
  have h := One.beta (A := sh A) (b := underOne b) (a := var 0)
  rw [cancel] at h
  refine ⟨.funPos (.body (.arg h)),outer A b a,?_,.arg .beta,fun p q => factor p q⟩
  rw [← result]
  exact .beta

theorem close (d : Diamond S X Y W) (Γ : List Term) :
    Diamond (bind Γ S) (bind Γ X) (bind Γ Y) (bind Γ W) := by
  induction Γ generalizing S X Y W with
  | nil => exact d
  | cons A Γ ih =>
    apply ih (S := pi A S) (X := pi A X) (Y := pi A Y) (W := pi A W)
    refine ⟨.cod d.left,.cod d.right,.cod d.first,.cod d.second,?_⟩
    intro Z p q
    obtain ⟨_,_,rfl,u,v⟩ := p.pi_inv
    obtain ⟨_,_,k,_,w⟩ := q.pi_inv
    cases k
    exact .pi u (d.least v w)

/-- Reopen the original dependent prefix in order. The returned
    assignment may have any type and every binder may have reduced. -/
theorem reopen (g : Valid Ω .only Γ) (d : Recover Ω [] (bind Γ W)) :
    Recover Ω Γ W := by
  induction Γ generalizing W with
  | nil => exact d
  | cons A Γ ih =>
    obtain ⟨_,x⟩ := ProductHead.previous (g.vars .zero)
    obtain ⟨_,r,_,v⟩ := ih (W := pi A W) (valid x) d
    obtain ⟨_,_,rfl,l,k⟩ := r.pi_inv
    obtain ⟨_,u⟩ := codomain v
    exact ⟨_,k,_,ContextForce.backStep x l u⟩

end FrontierResearch.TypedDiamond
