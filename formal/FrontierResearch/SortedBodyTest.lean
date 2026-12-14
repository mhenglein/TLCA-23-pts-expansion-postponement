import FrontierResearch.SortedBodyProbe

namespace FrontierResearch.SortedBody
open Tm Regular ContextStep SortWitness
open HeadCall (Recover CanType)
open NormalIdentity (checker seven)
open SortArgument (call five)
open PairWitness (hide root)
open ArgumentCriterion (Run Assigned)
open Universal (Ω)
universe u v
variable {S : Type u} {P : Spec S} {Γ : List (Tm S)} {e p : S}
  {I J A X a b B T : Tm S}

/-- J is the greatest R assignment of g e in the reduction order.
    Even a finite sequence of tracked changes to I cannot supply one. -/
structure Input (P : Spec S) (e : S) (Γ : List (Tm S)) (I J : Tm S) : Prop where
  domain : R P Γ I (sort e)
  argument : R P Γ (call e) J
  mismatch : Mismatch I J
  principal : ∀ {T}, R P Γ (call e) T → Red J T
  missed : ¬ Assigned P Γ (call e) I

def Test (P : Spec S) (e : S) :=
  ∀ {Γ I J}, Input P e Γ I J → Recover P (checker e I :: Γ) ((body e).inst (arg e))

theorem premises (r : ContextInput.Rules P e) (h : Input P e Γ I J) :
    let Δ := checker e I :: Γ
    R P Δ (sh I) (sort e) ∧ R P (sh I :: Δ) (body e) (sort e) ∧
      R P Δ (arg e) (sh J) ∧ Mismatch (sh I) (sh J) := by
  obtain ⟨k,d,_⟩ := prepare r.ax (r.rule _) h.domain
  exact ⟨.wk h.domain k,d,.wk h.argument k,h.mismatch.shift⟩

theorem nonproduct (h : Mismatch I J) : NoPi I := by
  intro D E
  refine transferPi (m := J) ?_ (Conv.red h.step.red).symm
  intro A B l
  obtain ⟨_,_,eq,_⟩ := h.2 _ l
  cases eq

/-- At these premises a typing of any reduct already gives the exact sort. -/
theorem exactResult (r : ContextInput.Rules P e) (h : Input P e Γ I J) :
    Recover P (checker e I :: Γ) ((body e).inst (arg e)) ↔
    R P (checker e I :: Γ) (seven e) (sort e) := by
  refine ⟨?_,fun z => ⟨_,.refl,_,z⟩⟩
  rintro ⟨_,l,g⟩
  cases (stable e).2.2 l
  have n : NoPi I := nonproduct h.mismatch
  exact test r.ax (r.rule _) h.domain n
    ((criterion r.ax (r.rule _) h.domain n (a := call e)).mp g)

theorem necessary (r : ContextInput.Rules P e) (ep : EP P) : Test P e := by
  intro Γ I J h
  obtain ⟨_,d,y,l⟩ := premises r h
  exact ⟨_,.refl,_,ofEP ep d y l.step.red⟩

private theorem reduceCall (r : ContextInput.Rules P e) (t : Test P e)
    (k : R P Γ (var 0) (ContextInput.checker e A B))
    (d : R P (A :: Γ) b B) (w : R P Γ (pi A B) (sort p))
    (y : R P Γ a X) (l : Red A X) : Recover P Γ (b.inst a) := by
  let m := tagged (var 0) b
  let I := app (lam A m) a
  let W := hide e A m a
  obtain ⟨_,z,g,_⟩ := PairWitness.construction r k d w y l
  obtain ⟨_,x⟩ := domain w
  have i : R P Γ I (sort e) := .app (B := sort e)
    (.reduce rfl (.abs z (.prod x ((valid z).sorts r.ax) (r.rule _))) (.pi l .refl)) y
  have j := SortArgument.applyAtSort r g (root _ _ _ _).red
  unfold PairWitness.up at j
  rw [inst_ren_succ] at j
  have u : Mismatch I (m.inst a) := by
    refine ⟨⟨A,m,a,rfl,rfl⟩,?_⟩
    intro U v
    change Red (app (app (var 0) a) (b.inst a)) U at v
    obtain ⟨_,_,rfl,_,_⟩ := ContextForce.rigid v
    exact ⟨_,_,rfl,by intro _ _ eq; cases eq⟩
  have q : ∀ {T}, R P (W :: Γ) (call e) T → Red (sh (m.inst a)) T := by
    intro T h
    have c := SortArgument.principal (.cons (root _ _ _ _) .nil) h
    unfold PairWitness.up at c
    rwa [inst_ren_succ] at c
  have v : CanType P (checker e (sh I) :: W :: Γ) (seven e) := by
    by_cases h : Assigned P (W :: Γ) (call e) (sh I)
    · obtain ⟨_,c,f⟩ := h
      have o := q f
      exact ⟨_, use r (.wk i g) j (u.shift.step.red.trans o) o (c.sorting (.wk i g))⟩
    obtain ⟨_,p,b⟩ := t ⟨.wk i g,j,u.shift,q,h⟩
    cases (stable e).2.2 p
    exact b
  have five := NormalIdentity.remove (valid j) v
  obtain ⟨_,c,_,m'⟩ := SortArgument.extract r g (.cons (root _ _ _ _) .nil) five
  change Red (app (app (var 0) a) (b.inst a)) _ at c
  obtain ⟨_,_,rfl,_,v⟩ := ContextForce.rigid c
  obtain ⟨_,_,_,j',_⟩ := Pair.appInv m'
  exact ⟨_,v,_,j'⟩

theorem calls (r : ContextInput.Rules P e) (t : Test P e) : HeadCall.Test P := by
  intro Γ A b a T d
  obtain ⟨_,_,f,y,_⟩ := Pair.appInv d
  obtain ⟨B,_,j,x,w⟩ := Repair.generation f
  obtain ⟨_,_,eq,l,_⟩ := j.pi_inv
  cases eq
  have v := ContextInput.prepare r w
  have k : R P (ContextInput.checker e A B :: Γ) (var 0)
      (ContextInput.checker e (sh A) (underOne B)) := .start v
  have z := reduceCall r t k (below x v) (.wk w v) (.wk y v) (l.ren Nat.succ)
  unfold underOne at z
  rw [← ren_inst] at z
  exact ContextForce.drop (valid w) z

theorem universal : (∀ (I : Type v) (H : Spec I), EP H) ↔ Test Ω none :=
  HeadCall.universal.trans ⟨fun t => necessary ContextForce.rules (HeadCall.fixed.mpr t),
    fun t => calls ContextForce.rules t⟩

theorem single : EP Delay.P ↔ Test Delay.P () := by
  have r : ContextInput.Rules Delay.P () := ⟨trivial,fun _ => trivial⟩
  exact ⟨necessary r,fun t => HeadCall.single.mpr (calls r t)⟩

end FrontierResearch.SortedBody
