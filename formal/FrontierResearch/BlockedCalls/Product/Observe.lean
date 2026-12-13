import FrontierResearch.BlockedCalls.Product.Example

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

theorem existsMove :
    Project E (test E gen) ∧ Move false B (test E gen) ∧
    Project B (test B gen) ∧ Move true B (test B gen) :=
  ⟨⟨_,_,realHead,.inl (.inl (.inl (.wrap .here)))⟩,
    ⟨_,_,realHead,.inl (.inl (.inl ⟨rfl,.inr ⟨_,.here,by intro h; cases h⟩⟩))⟩,
    ⟨_,_,sameHead,.inl (.inl (.inl (.wrap .here)))⟩,
    ⟨_,_,sameHead,.inl (.inl (.inl ⟨rfl,.inr ⟨_,.here,
      fun _ => ⟨id,⟨id,fun _ => rfl⟩,.nil⟩⟩⟩))⟩⟩

private theorem onlyWrap (w : Wrap 0 (called (ident E)) Y) : Y = E := by
  cases w with
  | here => rfl
  | left v => cases v <;> repeat' (rename_i z; cases z)
  | right v => cases v

private theorem rawReport (w : Report X (frame (ident E))) : X = E := by
  simp only [frame,called,B,E,base,expanded,fixed,s,ident,Report,or_false,false_or] at w
  rcases w with (w|(w|w))|w <;> cases w with
  | direct y => simp [Uses] at y
  | wrap h => first | exact onlyWrap h | (cases h <;> repeat' (rename_i v; cases v))

theorem onlyReport (w : Project X (test E gen)) : X = E := by
  obtain ⟨_,_,j,t⟩ := w
  rw [same j realHead rfl rfl] at t
  exact rawReport t

theorem onlyMove {q : Bool} (w : Move q X (test E gen)) : X = B ∧ q = false := by
  obtain ⟨_,_,j,t⟩ := w
  rw [same j realHead rfl rfl] at t
  simp only [frame,called,B,E,base,expanded,fixed,s,ident,Select,or_false,false_or] at t
  rcases t with (t|(t|t))|t <;> rcases t with ⟨rfl,u|⟨Y,h,e⟩⟩
  all_goals try simp [Uses] at u
  all_goals first | have eq := onlyWrap h | (cases h <;> repeat' (rename_i v; cases v))
  subst Y
  exact ⟨rfl,by
    cases q
    · rfl
    obtain ⟨_,_,p⟩ := e rfl
    cases p with | cons t _ => cases t⟩

theorem beforeStops : (∀ X, ¬ Project X (test E waitGen)) ∧
    (∀ X, ¬ Move false X (test E waitGen)) := by
  constructor <;> rintro X ⟨_,_,j,t⟩ <;> rw [same j otherHead rfl rfl] at t
  · simp only [frame,called,mask,B,E,base,expanded,fixed,s,ren,ident,Report,or_false,false_or] at t
    rcases t with (t|(t|(t|t)))|t <;> cases t with
    | direct u => simp [Uses] at u
    | wrap h => cases h <;> repeat' (rename_i v; cases v)
  simp only [frame,called,mask,B,E,base,expanded,fixed,s,ren,ident,Select,or_false,false_or] at t
  rcases t with (t|(t|(t|t)))|t <;> rcases t with ⟨_,u|⟨_,h,_⟩⟩
  all_goals first | simp [Uses] at u | (cases h <;> repeat' (rename_i v; cases v))

end Example

end FrontierResearch.BlockedCalls.Product
