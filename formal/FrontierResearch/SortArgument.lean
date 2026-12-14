import FrontierResearch.DisjointProductPoint
import FrontierResearch.PairWitness.Calls
import FrontierResearch.TwinStream
import FrontierResearch.NeutralSubst
namespace FrontierResearch.SortArgument
open Tm Regular ContextStep TwinStream
open HeadCall (CanType Recover)
open PairWitness (box hide)
universe u v
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)}
  {W X Y A B D V Z b a T : Tm S} {e p : S}

/-- The only free variable in these two expressions is g, index zero. -/
def call (e : S) := app (var 0) (sort e)
def five (e : S) := lam (sort e) (app (var 1) (sort e))

def Test (P : Spec S) (e : S) :=
  ∀ {Γ W}, R P Γ W (sort e) → CanType P (W :: Γ) (call e) →
    CanType P (W :: Γ) (five e)

/-- An untyped path to a product suffices for the call itself. -/
theorem applyAtSort (r : ContextInput.Rules P e) (w : R P Γ W (sort e))
    (f : Red W (pi (sort e) B)) : R P (W :: Γ) (call e) (sh (B.inst (sort e))) := by
  unfold sh
  rw [ren_inst]
  exact .app (.reduce rfl (.start w) (f.ren Nat.succ))
    (((valid w).extend w).sorts r.ax)

theorem expose (only : ∀ {s}, P.ax e s → s = e)
    (y : CanType P (W :: Γ) (call e)) : ∃ B, Red W (pi (sort e) B) := by
  obtain ⟨_,d⟩ := y
  obtain ⟨_,_,f,x,_⟩ := Pair.appInv d
  have k : Red (sh W) _ := Pair.varInv f .zero
  cases Uniqueness.view (Subject.sound x) with
  | ax h c =>
    cases only h
    obtain ⟨_,l,q⟩ := c.join
    cases l.fromSort
    have m := (k.trans (.pi q .refl)).ren Nat.pred
    unfold sh at m
    rw [Thin.lower] at m
    exact ⟨_,m⟩

private theorem agree (f : Red W (pi (sort e) B)) (h : Red W (pi X Y)) :
    Red X (sort e) := by
  obtain ⟨_,k,l⟩ := ((Conv.red f).symm.trans (.red h)).join
  obtain ⟨_,_,rfl,p,_⟩ := k.pi_inv
  obtain ⟨_,_,q,a,_⟩ := l.pi_inv
  cases q
  cases p.fromSort
  exact a

/-- The two exposed products can differ. Once one has an R sorting at e,
    the domain can be specialized at the literal sort by C031. -/
theorem fromProduct (r : ContextInput.Rules P e)
    (out : ∀ {s t}, P.rule s t e → t = e)
    (w : R P Γ W (sort e)) (f : Red W (pi (sort e) B))
    (l : Red W (pi X Y)) (z : R P Γ (pi X Y) (sort e)) :
    CanType P (W :: Γ) (five e) := by
  have x := agree f l
  obtain ⟨_,_,_,b,j⟩ := Pair.form z
  cases out j
  have u := (valid w).sorts r.ax
  have n : SortWitness.NoPi (sort e) := by intro _ _ k; cases k.fromSort
  obtain ⟨_,t,y⟩ := NeutralSubst.substitute n u (.red x) b u
  cases t.fromSort
  have v := applyAtSort r w (l.trans (.pi x .refl))
  have s := (valid v).sorts r.ax
  exact ⟨_,.abs (.wk v s) (.prod s (.wk (.wk y w) s) (r.rule _))⟩

theorem necessary (r : ContextInput.Rules P e) (only : ∀ {s}, P.ax e s → s = e)
    (out : ∀ {s t}, P.rule s t e → t = e) (ep : EP P) : Test P e := by
  intro Γ W w y
  obtain ⟨_,f⟩ := expose only y
  have v := Repair.exactSort (Repair.drop (ep _ _ _ (Subject.reduction (Subject.sound w) f)))
  exact fromProduct r out w f f v

end FrontierResearch.SortArgument
