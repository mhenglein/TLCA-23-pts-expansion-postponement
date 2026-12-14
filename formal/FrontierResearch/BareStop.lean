import FrontierResearch.NormalIdentitySharp

namespace FrontierResearch.BareStop
open Tm Regular ContextStep BareResult DeferredSort
open Universal (Ω)
open NormalIdentity (seven)
universe u v
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {e : S}
  {A U V W T X B b a : Tm S}

def H (e : S) := pi (sort e) (sort e)
def family (e : S) (i : Nat) := pi (sort e) (app (var (i+1)) (var 0))

theorem bare (e : S) (i : Nat) : Bare (family e i) := .prod .sort (.app .var .var)

theorem typed (r : ContextInput.Rules P e) (v : Valid P .only Γ) :
    R P (H e :: Γ) (family e 0) (sort e) := by
  have s := v.sorts r.ax
  have h := Has.prod s (.wk s s) (r.rule _)
  have t := Has.wk s h
  exact .prod t (.app (B := sort e) (.wk (.start h) t) (.start t)) (r.rule _)

private theorem never {i : Nat} (c : Conv (app (var i) a) (pi A B)) : False := by
  obtain ⟨_,l,r⟩ := c.join
  obtain ⟨_,rfl,_⟩ := ContextForce.spine l
  obtain ⟨_,_,eq,_⟩ := r.pi_inv
  cases eq

private theorem atProduct {i : Nat} (l : ListAt P Δ (family e i) U) (q : Red U (pi A B)) :
    ∃ V, Red U V ∧ Bare V := by
  cases l with
  | nil c => exact ⟨_,(bare _ _).down c.symm,bare _ _⟩
  | @arg _ _ X Y m c _ t =>
    have x := convSub (Uniqueness.piParts c).2 (single m)
    have j : Conv (app (var i) m) (Y.inst m) := x
    cases t.change j with
    | nil z => exact (never (z.trans (.red q))).elim
    | arg z => exact (never z).elim

/-- The empty stop is bare. After a single call the head is a variable
    and cannot expose a product, even via conversion. -/
theorem products : ProductsOnly P Γ (family e 0) := by
  intro Δ σ _ keeps U A B l t
  obtain ⟨j,_,u⟩ := keeps 0 (Nat.zero_le _)
  simp only [family,Tm.sub,lift,u,Tm.ren] at l
  exact atProduct (i := j) l t

/-- Q041's actual substitution conclusion is unconditional here.
    It even holds for every bare declaration with the exact assignment. -/
theorem substitute (n : Bare A) (d : R P (A :: Γ) b B) (g : R P Γ a X) (c : Conv A X) :
    R P Γ (b.inst a) (B.inst a) := instantiate d (.reduce rfl g (n.down c.symm))

/-- Only test the family in the context immediately after h. -/
def Test (P : Spec S) (e : S) :=
  ∀ {Γ}, Valid P .only Γ → Safe P 0 (H e :: Γ) (family e 0)

theorem ofEP (ep : EP P) : Test P e :=
  by
    intro Γ v Δ k σ w h U l n
    exact DeferredSort.criterion.mp ep _ _

end FrontierResearch.BareStop
