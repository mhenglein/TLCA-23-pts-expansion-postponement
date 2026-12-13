import FrontierResearch.BlockedCalls.Product.Silent

namespace FrontierResearch.BlockedCalls.Product
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
open WrappedCalls.Projection WrappedCalls.Descent
open FrontierResearch.Loop (Term s arr)
open Delay (P)
open WrappedCalls.Checks (base)
variable {m n f g a b L X Y A B T U V Z : Term} {Γ : List Term}
  {σ τ : Nat → Term} {i : Nat}


def mask (m : Term) := app (lam s (m.ren Nat.succ)) s

theorem unmask (m : Term) : Head (mask m) m := by
  unfold mask
  exact .cons .root (by rw [inst_ren_succ]; exact .nil)

def self (X : Term) := arr X X
def family (X : Term) := pi (self X) s
def takes (X T : Term) := pi (self X) (app (T.ren Nat.succ) (var 0))

def use (u : Term) := lam s (lam (family (var 0))
  (lam (takes (var 1) (var 0)) (app (var 0) u)))

def gen := use (ident (var 2))
def waitGen := use (mask (ident (var 2)))
def genTy := pi s (pi (family (var 0)) (pi (takes (var 1) (var 0))
  (app (var 1) (ident (var 2)))))

theorem genTyped : R P [] gen genTy :=
  Certify.sound (k := 20) ⟨fun h => .ax h,fun h => by cases h⟩ rfl

theorem waitTyped : R P [] waitGen genTy := by
  have r : R P [] waitGen (pi s (pi (family (var 0)) (pi (takes (var 1) (var 0))
      (app (var 1) (mask (ident (var 2))))))) :=
    Certify.sound (k := 20) ⟨fun h => .ax h,fun h => by cases h⟩ rfl
  exact .reduce rfl r (.pi .refl (.pi .refl (.pi .refl (.app .refl (unmask _).red))))

theorem enable : Red waitGen gen :=
  .lam .refl (.lam .refl (.lam .refl (.app .refl (unmask _).red)))

theorem waiting : SilentArgs waitGen := by
  simp only [waitGen,use,takes,family,ident,mask,self,arr,s,ren,SilentArgs]
  repeat' first | exact True.intro | constructor | intro y h; cases h

def run (x t g : Term) := app (app (app gen x) t) g

theorem dropUp (x y : Term) : (x.ren Nat.succ).sub (single y) = x := inst_ren_succ x y

theorem expose (x t g : Term) : Head (run x t g) (app g (ident x)) := by
  refine .cons (.left (.left .root)) (.cons (.left .root) (.cons .root ?_))
  simp only [inst,sub,sub_ren_succ,single,lift,ident,dropUp]
  exact .nil


theorem sortOf (d : D P Γ m T) : D P Γ T s := by
  rcases regular d with ⟨_,rfl⟩|⟨_,j⟩
  · exact (valid d).sorts trivial
  exact j

theorem abstractAt (d : D P Γ X s) (v : D P (X :: Γ) b T) :
    D P Γ (lam X b) (pi X T) :=
  .abs (s := ()) v (.prod d (sortOf v) trivial)

theorem underNew (d : D P (X :: Γ) b T) (j : D P Γ Y s)
    (h : Red Y X) : D P (Y :: Γ) b T := by
  have v : MapTo P .ordinary (X :: Γ) (Y :: Γ) var := by
    refine ⟨(valid j).extend j,?_⟩
    intro i U l
    rw [sub_id]
    cases l with
    | zero => exact .conv rfl (.start j) (.wk (Subject.reduction j h) j) (.red (h.ren _))
    | succ g => exact .wk ((valid j).vars g) j
  simpa only [sub_id] using transport d v

theorem maskTyped (d : D P Γ m T) : D P Γ (mask m) T := by
  have x : D P Γ s s := (valid d).sorts trivial
  have v := Has.app (abstractAt x (Has.wk d x)) x
  rwa [inst_ren_succ] at v

theorem genFirst (x : D P Γ X s) :
    D P Γ (app gen X) (pi (family X) (pi (takes (X.ren Nat.succ) (var 0))
      (app (var 1) (ident ((X.ren Nat.succ).ren Nat.succ))))) := by
  have t := Has.app (TypeEquation.inContext (Subject.sound genTyped) (valid x) (by intro; rfl)) x
  simp only [takes,family,self,arr,ident,inst,sub,single,lift,ren] at t ⊢
  exact t

theorem genSecond (x : D P Γ X s) (t : D P Γ T (family X)) :
    D P Γ (app (app gen X) T)
      (pi (takes X T) (app (T.ren Nat.succ) (ident (X.ren Nat.succ)))) := by
  have q := Has.app (genFirst x) t
  simp only [takes,self,arr,ident,inst,sub,sub_ren_succ,single,lift,dropUp] at q ⊢
  exact q

theorem genTypedRun (x : D P Γ X s) (t : D P Γ T (family X))
    (k : D P Γ g (takes X T)) : D P Γ (run X T g) (app T (ident X)) := by
  have v := Has.app (genSecond x t) k
  simp only [ident,inst,sub,lift,dropUp] at v
  exact v

end FrontierResearch.BlockedCalls.Product
