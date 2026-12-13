import FrontierResearch.BlockedCalls.LossChain.Frozen

namespace FrontierResearch.BlockedCalls.LossChain
open Tm Regular Uniqueness Demand TwinStream HeadFrame
open WrappedCalls WrappedCalls.Supply WrappedCalls.Occurrence
universe u
variable {S : Type u} {m n b a f A B T X Y L : Tm S}
  {P : Spec S} {Γ : List (Tm S)} {σ : Nat → Tm S}
open WrappedCalls.Projection WrappedCalls.Descent

/-- Check the first lambda on each syntax branch separately.
    The ambient applications and products need no typing. -/
def LocalTypes : Tm S → Prop
  | var _ | sort _ => True
  | app f a | pi f a => LocalTypes f ∧ LocalTypes a
  | lam L b => ∃ Q Δ U, D Q Δ (lam L b) U

theorem localOfTyped (g : D P Γ m T) : LocalTypes m := by
  induction m generalizing Γ T with
  | var | sort => trivial
  | lam => exact ⟨_,_,_,g⟩
  | app _ _ u v =>
    cases view g with | app a b _ => exact ⟨u a,v b⟩
  | pi _ _ u v =>
    cases view g with | prod a b _ _ => exact ⟨u a,v b⟩

theorem Later.red (p : Later m n) : Red m n := by
  induction p with
  | hide _ _ j _ ih => exact .trans j.red ih
  | var | sort => exact .refl
  | lam _ _ u v => exact .lam u v
  | app _ _ u v => exact .app u v
  | pi _ _ u v => exact .pi u v

private def Images (σ : Nat → Tm S) (X : Tm S) :=
  ∀ i, (∃ j, σ i = var j) ∨ σ i = X

private theorem up (h : Images σ X) (c : Shut X) : Images (lift σ) X := by
  rintro (_|i)
  · exact .inl ⟨_,rfl⟩
  rcases h i with ⟨_,e⟩|e
  · rw [lift,e]
    exact .inl ⟨_,rfl⟩
  rw [lift,e,c.renames]
  exact .inr rfl

private theorem closeBook (g : LocalTypes m) (b : Book m) (w : Book X)
    (c : Shut X) (a : ∀ Y, X ≠ ident Y) (p : Images σ X) : Book (m.sub σ) := by
  induction m generalizing σ with
  | var i =>
    rw [sub]
    rcases p i with ⟨_,e⟩|e
    · rw [e]; exact .var
    rw [e]; exact w
  | sort => exact .sort
  | app _ _ u v => cases b with | app x y => exact .app (u g.1 x p) (v g.2 y p)
  | pi _ _ u v => cases b with | pi x y => exact .pi (u g.1 x p) (v g.2 y (up p c))
  | lam =>
    obtain ⟨Q,Δ,U,d⟩ := g
    apply b.sub d
    · intro i ρ
      rcases p i with ⟨_,e⟩|e
      · rw [e]; exact .var
      rw [e,c.renames]; exact w
    intro i Y e
    rcases p i with ⟨_,r⟩|r
    · rw [r] at e; cases e
    exact (a Y (r.symm.trans e)).elim

def Usable (n : Tm S) :=
  ∃ A B, Head n (pi A B) ∧ Book (pi A B) ∧ LocalTypes (pi A B)

theorem recoverTrial (p : Later m (n.inst X)) (d : D P Γ m T)
    (w : Book X) (c : Shut X) (a : ∀ Y, X ≠ ident Y) (z : Usable n) :
    Covered m := by
  obtain ⟨A,B,j,q,u⟩ := z
  have i : Images (single X) X := by
    rintro (_|j)
    · exact .inr rfl
    exact .inl ⟨_,rfl⟩
  exact p.covered (Subject.reduction d p.red)
    ⟨_,_,mapHead j (single X),closeBook u q w c a i⟩

variable {W G : Nat → Tm S} {C : Tm S}

theorem Tower.localTrial (h : Tower W G) (d : D P Γ (C.inst (W 0)) T) (k : Nat)
    (u : Usable (trial C G k)) : Covered (C.inst (W 0)) := by
  have p : Later (C.inst (W 0)) ((trial C G k).inst (W k)) := by
    have z := h.expansion k 0
    rw [Nat.zero_add] at z
    have e : (fun i => (plug (cut G 0 k) i).sub (single (W k))) =
        single ((cut G 0 k).sub (single (W k))) := by
      funext i; cases i <;> rfl
    rw [trial,inst,inst,sub_sub,e]
    exact (Later.refl _).inst z
  refine recoverTrial p d (h.record k) (h.closed k) ?_ u
  intro Y e
  obtain ⟨_,s,_⟩ := h.next k
  rw [e] at s
  cases s

/-- A typed failure rules out even mutually unrelated typings of
    the first lambdas in any covered finite product. -/
theorem Tower.barrier (h : Tower W G) (d : D P Γ (C.inst (W 0)) T)
    (f : Fails (C.inst (W 0))) :
    ∃ K, ∀ k, (K ≤ k → Ready (trial C G k)) ∧
      ∀ A B, Head (trial C G k) (pi A B) → Book (pi A B) → ¬ LocalTypes (pi A B) := by
  obtain ⟨K,t⟩ := h.obstruction (P := P) C f.2.1 f.2.2
  exact ⟨K,fun k => ⟨fun l => (t k l).1,
    fun _ _ j b u => f.2.2 (h.localTrial d k ⟨_,_,j,b,u⟩)⟩⟩

open FrontierResearch.Loop WrappedCalls.Checks

/-- The open term has no ordinary typing in any context. Its
    first product suffices at every depth, including zero. -/
theorem frozenTransfer (k : Nat) :
    Usable (tryAt k) ∧ (∀ Δ T, ¬ D Delay.P Δ (tryAt k) T) ∧ Covered (frozen.inst (spin 0)) := by
  have u : Usable (tryAt k) := by
    have p := everyCut k
    obtain ⟨A,B,j,b⟩ := p
    have h : Head (tryAt k) base := by
      simp only [tryAt,trial,frozen,sub]
      exact .cons .root (.cons .root .nil)
    refine ⟨_,_,h,?_,⟨trivial,trivial⟩⟩
    rwa [same j h rfl rfl] at b
  have d : D Delay.P [] (frozen.inst (spin 0)) s := atProgram.symm ▸ Subject.sound real
  exact ⟨u,fun _ _ => noConversion k,echoTower.localTrial d k u⟩

private theorem operatorTyped : D Delay.P [] echo (arr s s) :=
  Subject.sound (Certify.sound (k := 12) ⟨fun x => .ax x,fun h => by cases h⟩ rfl)

private theorem cuts (i k : Nat) : D Delay.P [s] (cut (fun _ => echo) i k) s := by
  have z : D Delay.P [] s s := .ax trivial
  induction k generalizing i with
  | zero => exact .start z
  | succ k ih =>
    have e : D Delay.P [s] echo (arr s s) := .wk operatorTyped z
    exact Has.app e (ih (i+1))

private theorem pair (k : Nat) : Book (tryAt k) ∧ LocalTypes (tryAt k) := by
  have v : D Delay.P [] s s := .ax trivial
  have a : D Delay.P [s] s s := .wk v v
  let K := cut (fun _ => echo) 0 k
  have z : D Delay.P [s] (slot K) s := .prod a (.wk (cuts 0 k) a) trivial
  have y : D Delay.P [s] (ident (slot K)) (arr (slot K) (slot K)) :=
    .abs (s := ()) (.start z) (.prod z (.wk z z) trivial)
  have q : Book (slot K) := by
    have d : D Delay.P [s] (slot (var 0)) s := by
      exact .prod a (.wk (.start v) a) trivial
    have b := trials echoTower.operator (fun _ => freeRecord operatorTyped rfl) d (.pi .sort .var) k
    simp only [trial,slot,arr,sub,sub_ren_succ] at b
    exact b
  have r : Book (ident (slot K)) := by
    refine .lam q .var ?_ ?_
    · intro z w
      cases w with | direct j => cases j | wrap j => cases j
    intro h
    cases h
  have d : D Delay.P [] (app (recv (spin 0)) (ident (slot (spin 0)))) s := Subject.sound real
  cases view d with
  | app f _ _ =>
    have c := TypeEquation.closed f
    have m := freeRecord f (by rfl)
    have e : tryAt k = app (recv (spin 0)) (ident (slot K)) := by
      simp only [tryAt,trial,frozen,sub,c _,ident,slot,arr,sub_ren_succ]
      rfl
    rw [e]
    exact ⟨.app m r,localOfTyped f,localOfTyped y⟩

/-- Keep the ill-typed application in the product. Both lambdas
    still pass the local test in their own contexts. -/
theorem surviving (k : Nat) :
    Usable (pi (tryAt k) s) ∧ (∀ Δ T, ¬ D Delay.P Δ (pi (tryAt k) s) T) ∧
      D Delay.P [] ((pi frozen s).inst (spin 0)) s ∧ Covered ((pi frozen s).inst (spin 0)) := by
  obtain ⟨b,y⟩ := pair k
  have p : Usable (pi (tryAt k) s) := ⟨_,_,.nil,.pi b .sort,y,trivial⟩
  have t : D Delay.P [] ((pi frozen s).inst (spin 0)) s := by
    have d : D Delay.P [] (frozen.inst (spin 0)) s := atProgram.symm ▸ Subject.sound real
    have z : D Delay.P [] s s := .ax trivial
    exact .prod d (.wk z d) trivial
  refine ⟨p,?_,t,echoTower.localTrial t k p⟩
  intro Δ T h
  cases view h with | prod d _ _ _ => exact noConversion k d

end FrontierResearch.BlockedCalls.LossChain
