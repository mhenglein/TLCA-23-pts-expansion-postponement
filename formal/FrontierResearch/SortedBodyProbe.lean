import FrontierResearch.SortedBodyFixed

namespace FrontierResearch.SortedBody
open Tm Regular ContextStep SortWitness
open HeadCall (Recover CanType)
open NormalIdentity (checker family)
universe u
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e : S}
  {I a U y : Tm S}

/-- Fresh k has type (e → I) → e. The argument is weakened past k and d. -/
def probe (e : S) (a : Tm S) := (body e).inst (sh a)

def SortedAt (P : Spec S) (Γ : List (Tm S)) (I a : Tm S) :=
  ∃ Y p, R P Γ a Y ∧ R P Γ Y (sort p) ∧ Conv I Y

/-- Change the prefix by any exact R substitution keeping the
    domain unable to reach a product. The new body is arbitrary. -/
def Uniform (P : Spec S) (Γ : List (Tm S)) (I a : Tm S) :=
  ∀ {Δ σ b T}, MapTo P .only Γ Δ σ → NoPi (I.sub σ) →
    R P (I.sub σ :: Δ) b T →
    Repair.Infer P Δ (b.inst (a.sub σ)) (T.inst (a.sub σ))

theorem replay (z : SortedAt P Γ I a) : Uniform P Γ I a := by
  obtain ⟨_,_,m,x,c⟩ := z
  intro Δ σ b T w n d
  have p := convSub c σ
  exact NeutralSubst.substitute (transferPi n p) (transport x w) p d (transport m w)

variable (ax : P.ax e e) (rule : P.rule e e e)
include ax rule

/-- Read a compatible sorted assignment off the application. Substitute
    e for d and the constant function returning e for k in both premises. -/
theorem read (i : R P Γ I (sort e))
    (g : CanType P (checker e I :: Γ) (app (var 0) (lam (sort e) y))) :
    SortedAt P Γ I ((y.inst (sort e)).inst (lam (family e I) (sort e))) := by
  obtain ⟨_,d⟩ := g
  obtain ⟨_,_,f,z,_⟩ := Pair.appInv d
  obtain ⟨B,_,l,m,w⟩ := Repair.generation z
  obtain ⟨_,x⟩ := codomain w
  have k : Red (pi (sh (family e I)) (sort e)) _ := Pair.varInv f .zero
  obtain ⟨_,_,eq,h,_⟩ := k.pi_inv
  cases eq
  have t : Conv (pi (sort e) (sh (sh I))) (pi (sort e) B) := by
    have u := (Conv.red h).trans (.symm (.red l))
    simp only [family,sh,ren,ren_ren] at u ⊢
    exact u
  have s := (valid w).sorts ax
  have v := (prepare ax rule i).2.2
  refine ⟨_,_,instantiate (instantiate m s) v,instantiate (instantiate x s) v,?_⟩
  have c := convSub (Uniqueness.piParts t).2 (single (sort e))
  rw [← Tm.inst,inst_ren_succ] at c
  have q := convSub c (single (lam (family e I) (sort e)))
  rw [← Tm.inst,inst_ren_succ] at q
  exact q

theorem test (i : R P Γ I (sort e)) (n : NoPi I) (u : Uniform P Γ I a) :
    R P (checker e I :: Γ) (probe e a) (sort e) := by
  obtain ⟨k,d,_⟩ := prepare ax rule i
  have w : MapTo P .only Γ (checker e I :: Γ) (fun j => var (Nat.succ j)) := by
    refine ⟨valid (.start k),?_⟩
    intro j A h
    rw [← ren_as_sub]
    exact .wk ((valid i).vars h) k
  have v := u (b := body e) (T := sort e) w
  rw [← ren_as_sub,← ren_as_sub] at v
  have p : NoPi (sh I) := by
    intro A B l
    have h := l.ren Nat.pred
    rw [Thin.lower] at h
    exact n h
  exact Repair.exactSort (v p d)

theorem criterion (i : R P Γ I (sort e)) (n : NoPi I) :
    CanType P (checker e I :: Γ) (probe e a) ↔ Uniform P Γ I a := by
  refine ⟨fun g => ?_,fun u => ⟨_,test ax rule i n u⟩⟩
  have z := read ax rule (y := sh (sh a)) i g
  unfold sh at z
  rw [inst_ren_succ,inst_ren_succ] at z
  intro Δ σ b T
  exact replay z

/-- The same reduct works for every change of prefix and every body.
    No typing of the original argument is required. -/
theorem weak (i : R P Γ I (sort e)) (n : NoPi I) :
    Recover P (checker e I :: Γ) (probe e a) ↔
      ∃ v, Red a v ∧ Uniform P Γ I v := by
  constructor
  · rintro ⟨_,l,g⟩
    obtain ⟨_,rfl,b⟩ := ContextForce.spine (a := lam (sort e) (sh (sh a))) l
    obtain ⟨_,_,rfl,p,q⟩ := Root.fromLam b
    cases p.fromSort
    have d := q.sub (single (sort e))
    rw [← Tm.inst,inst_ren_succ] at d
    have z := d.sub (single (lam (family e I) (sort e)))
    rw [← Tm.inst,inst_ren_succ] at z
    refine ⟨_,z,?_⟩
    intro Δ σ b T
    exact replay (read ax rule i g)
  · rintro ⟨v,l,u⟩
    exact ⟨_,Root.arg (body e) (l.ren Nat.succ),_,test ax rule i n u⟩

end FrontierResearch.SortedBody
