import HeadFlatten

/-! A substitution may supply programs in place of normal actuals.
Declarations in the source telescope can depend on all earlier entries. -/
namespace FrontierResearch.HeadDelivery
open Tm Regular
open ExtraArgument.Fixed (NF NonLam Passive)
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)}
  {A B C X Y T U V m b n f a : Tm S} {i j : Nat} {s t : S}
  {σ τ : Nat → Tm S} {ρ κ : Nat → Nat}

open NormalTelescope
open NormalReturn (arr arrRen)
open ContextStep (sh)
open TwinStream (Head)
variable {e p q o : S} {Z : List (Tm S)} {w v w' : Params P}
  {M N F L Q K : Tm S}

open NeutralReflect (Covered Tree)
variable {d : Tm S}

structure Values (P : Spec S) (e : S) (Z Γ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  typing : MapTo P .ordinary Z Γ σ
  run : ∀ {i A}, Lookup Z i A → Program P e Γ (σ i) (A.sub σ)

theorem Values.older (v : Values P e (A :: Z) Γ σ) :
    Values P e Z Γ (tail σ) := by
  refine ⟨Regular.tail v.typing, ?_⟩
  intro i T l
  have h := v.run (.succ l)
  rw [sub_ren] at h
  exact h

theorem Values.last (v : Values P e (A :: Z) Γ σ) :
    D P Γ (σ 0) (A.sub (tail σ)) ∧ Program P e Γ (σ 0) (A.sub (tail σ)) := by
  have h := v.run .zero
  have x := v.typing.vars .zero
  rw [sub_ren] at h x
  exact ⟨x, h⟩

theorem deliverLast (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (v : Values P e (A :: Z) Γ σ) (x : R P Z A (sort s))
    (y : R P (A :: Z) T (sort t)) (j : R P (A :: Z) m T)
    (d : Program P e Γ ((lam A (give e T m)).sub (tail σ))
      ((pi A (ask e T m)).sub (tail σ))) :
    Program P e Γ (m.sub σ) (T.sub σ) := by
  have f := askSort r y j
  have w := v.older.typing
  have h := transport (Subject.sound x) w
  have b := transport (Subject.sound f) (Regular.extend w h)
  have l := transport (Subject.sound (.abs (giveType r y j) (.prod x f (r.rule _)))) w
  have k := application r test c h b (r.rule _) l v.last.1 d v.last.2
  rw [finish, askSub] at k
  have p := transport (Subject.sound y) v.typing
  have q := transport (Subject.sound j) v.typing
  refine flatten r test c k ?_ p q
  apply Head.cons .root
  rw [finish, giveSub]
  exact .nil

theorem substitution (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (z : Tel P Z) (v : Values P e Z Γ σ)
    (x : R P Z T (sort s)) (d : R P Z m T) (n : NF m) (k : NF T) :
    Program P e Γ (m.sub σ) (T.sub σ) := by
  induction z generalizing m T s σ with
  | nil =>
    apply leaf r test c _ (transport (Subject.sound d) v.typing)
      (transport (Subject.sound x) v.typing)
    rwa [closed d]
  | cons z na a ih =>
    have h := askSort r x d
    have t := Has.prod a h (r.rule _)
    have g := Has.abs (giveType r x d) t
    exact deliverLast r test c v a x d
      (ih v.older t g (.lam na (giveNF e k n)) (.pi na (askNF e k n)))

theorem ofTrees (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (z : Tel P Z) (d : MapTo P .ordinary Z Γ σ)
    (n : ∀ {i A}, Lookup Z i A → Tree (σ i)) : Values P e Z Γ σ := by
  refine ⟨d, ?_⟩
  intro i A l
  obtain ⟨_, t⟩ := FailedReturn.assigned z.valid l
  exact tree r test c (n l) (d.vars l) (transport (Subject.sound t) d)

end FrontierResearch.HeadDelivery
