import FrontierResearch.BlockedCalls.Product.Force

namespace FrontierResearch.BlockedCalls.Product
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
open WrappedCalls.Projection WrappedCalls.Descent
open FrontierResearch.Loop (Term s arr)
open Delay (P)
open WrappedCalls.Checks (base)
variable {m n f g a b L X Y A T U V Z : Term} {Γ : List Term}
  {σ τ : Nat → Term} {i : Nat}

namespace Example

def B := base
def E := expanded
def fixed := lam s s
def called (u : Term) := app (app u (var 0)) s
def frame (u : Term) := pi (app (lam B (called u)) fixed) s
def handler := lam (self B) (frame (var 1))
def test (x g : Term) := app (app (app g x) (lam (self x) s)) handler
def container (x g : Term) :=
  pi (app (lam (arr B s) s) (lam (test x g) (app (var 0) s))) s

theorem tests :
    R P [] (test E gen) s ∧ R P [] (test E waitGen) s ∧ R P [] (test B gen) s := by
  refine ⟨?_,?_,?_⟩ <;> exact Certify.certificate (k := 27) rfl

theorem packed :
    R P [] (container E gen) s ∧ R P [] (container E waitGen) s ∧ R P [] (container B gen) s := by
  refine ⟨?_,?_,?_⟩ <;> exact Certify.certificate (k := 35) rfl

theorem changes (X : Term) : Switch (container X waitGen) (container X gen) :=
  .dom (.right (.ann (.left (.left (.left .atGen)))))

theorem endpoints : Target (container E waitGen) ∧ Target (container E gen) :=
  ⟨⟨⟨_,_,rfl⟩,Subject.sound packed.2.1,.pi .beta .refl⟩,
   ⟨⟨_,_,rfl⟩,Subject.sound packed.1,.pi .beta .refl⟩⟩

theorem projected (X g : Term) : Project (test X g) (container X g) :=
  ⟨_,_,.nil,.inl (.inr (.inl (.direct (.inl rfl))))⟩

theorem selected (X g : Term) : Move true (test X g) (container X g) :=
  ⟨_,_,.nil,.inl (.inr (.inl ⟨rfl,.inl (.inl rfl)⟩))⟩

theorem openStall (X : Term) : ¬ Ready (test X (var 0)) := by
  rintro ⟨_,_,p⟩
  cases p with
  | cons t _ => cases t with | left t => cases t with | left t => cases t with | left t => cases t

theorem openForce : Forced (test E (var 0)) (single gen) :=
  ⟨_,0,3,.nil,rfl,.more (.more (.more .here)),Nat.le_refl 3⟩

theorem openFails : ¬ LossChain.LocalTypes (container E (var 0)) := by
  intro t
  obtain ⟨_,_,_,d⟩ := t.1.2
  cases view d with
  | abs h _ _ =>
    exact openStall E ((Want.direct (eq := true) (show Uses 0 (app (var 0) s) from .inl rfl)).ready h)

theorem realHead : Head (test E gen) (frame (ident E)) :=
  .cons (.left (.left .root)) (.cons (.left .root) (.cons .root (.cons .root .nil)))

theorem otherHead : Head (test E waitGen) (frame (mask (ident E))) :=
  .cons (.left (.left .root)) (.cons (.left .root) (.cons .root (.cons .root .nil)))

theorem sameHead : Head (test B gen) (frame (ident B)) :=
  .cons (.left (.left .root)) (.cons (.left .root) (.cons .root (.cons .root .nil)))

theorem plugBoth (g : Term) : (container E (var 0)).inst g = container E g := rfl

theorem active : Active E (test E gen) :=
  ⟨⟨_,_,.nil⟩,_,_,expose E (lam (self E) s) handler,
    .root (Hit.may (.dom (.left (.body .here)))),_,_,.nil⟩

theorem noActive (Y : Term) : ¬ Active Y (test E waitGen) := by
  apply SilentArgs.inactive
  have q : SilentArgs (test E waitGen) := by
    have t := waiting
    change SilentArgs (app (app (app waitGen E) _) _)
    refine ⟨⟨⟨t,?_,?_⟩,?_,?_⟩,?_,?_⟩ <;>
      simp only [handler,frame,called,E,expanded,ident,s,B,base,self,arr,ren,under,fixed,SilentArgs] <;>
      repeat' first | exact True.intro | constructor | intro Z e; cases e
  exact q
end Example

end FrontierResearch.BlockedCalls.Product
