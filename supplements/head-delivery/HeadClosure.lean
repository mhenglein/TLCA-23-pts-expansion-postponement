import HeadSubstitution

/-! A finite presentation by ordinary applications and simultaneous
substitutions in normal judgments. No assumption about Six occurs here. -/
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

inductive Closure (P : Spec S) (Γ : List (Tm S)) : Tm S → Tm S → Prop where
  | nf {m T s : _} : NF m → D P Γ m T → D P Γ T (sort s) → Closure P Γ m T
  | app {f a A B : _} : Closure P Γ f (pi A B) → Closure P Γ a A →
      Closure P Γ (app f a) (B.inst a)
  | conv {m T U s : _} : Closure P Γ m T → D P Γ U (sort s) → Conv T U → Closure P Γ m U
  | subst {Z σ m T s : _} : Tel P Z → R P Z T (sort s) → R P Z m T → NF m → NF T →
      MapTo P .ordinary Z Γ σ → (∀ {i A}, Lookup Z i A → Closure P Γ (σ i) (A.sub σ)) →
      Closure P Γ (m.sub σ) (T.sub σ)

theorem Closure.typed (h : Closure P Γ m T) : D P Γ m T := by
  induction h with
  | nf _ d _ => exact d
  | app _ _ i j => exact .app i j
  | conv _ k l i => exact .conv rfl i k l
  | subst _ _ d _ _ v => exact transport (Subject.sound d) v

theorem Closure.program (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (h : Closure P Γ m T) : Program P e Γ m T := by
  induction h with
  | nf n d t => exact leaf r test c n d t
  | app f a i j =>
    rcases regular f.typed with ⟨_, w⟩ | ⟨_, y⟩
    · cases w
    cases Uniqueness.view y with
    | prod x b rule _ => exact application r test c x b rule f.typed a.typed i j
  | conv _ _ l i => exact i.change l
  | subst z x d n k v _ i => exact substitution r test c z ⟨v, i⟩ x d n k

theorem ofTree (n : Tree m) (d : D P Γ m T) (t : D P Γ T (sort s)) : Closure P Γ m T := by
  induction n generalizing T s with
  | nf u => exact .nf u d t
  | app _ _ i j =>
    cases Uniqueness.view d with
    | app a b eq =>
      rcases regular a with ⟨_, l⟩ | ⟨_, p⟩
      · cases l
      obtain ⟨_, x⟩ := domain p
      exact .conv (.app (i a p) (j b x)) t eq

def Reaches (P : Spec S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∃ v, Red m v ∧ Closure P Γ v T

theorem Reaches.generated (r : Rules P e) (test : ClosedSpecializes P e) (c : Covered P Γ)
    (k : P.ax s t) (h : Reaches P Γ m (sort s)) : NeutralReflect.Generated P Γ m := by
  obtain ⟨_, j, a⟩ := h
  exact ((a.program r test c).generate r test c k a.typed).before j

theorem Reaches.ofWN (h : PrincipalSupply.WN m) (d : D P Γ m T) (t : D P Γ T (sort s)) :
    Reaches P Γ m T := by
  obtain ⟨_, j, k⟩ := h
  exact ⟨_, j, .nf k (Subject.reduction d j) t⟩

end FrontierResearch.HeadDelivery
