import FrontierResearch.InertModel.Binders
import FrontierResearch.Pair

namespace FrontierResearch.InertModel
open Tm Regular Root Spines
universe u
variable {S : Type u} {P : Spec S} {s t : S} {K : Class P}
  {Γ Δ : List (Tm S)} {σ : Nat → Tm S} {ρ : Nat → Nat}
  {T A B X Y m : Tm S}

/-- Weakening goes through both premises of a product. -/
private def Emb (Γ Δ : List (Tm S)) (ρ : Nat → Nat) :=
  ∀ {i T}, Lookup Γ i T → Lookup Δ (ρ i) (T.ren ρ)

private theorem underEmb (e : Emb Γ Δ ρ) : Emb (A :: Γ) (A.ren ρ :: Δ) (under ρ) := by
  have sh (m : Tm S) : (m.ren Nat.succ).ren (under ρ) = (m.ren ρ).ren Nat.succ := by
    rw [ren_ren,ren_ren]; rfl
  intro i T h
  cases h with
  | zero => rw [sh]; exact .zero
  | succ k => rw [sh]; exact .succ (e k)

private theorem move (g : Good K Γ m T) (h : Emb Γ Δ ρ) :
    Good K Δ (m.ren ρ) (T.ren ρ) := by
  intro w σ e
  rw [sub_ren,sub_ren]
  refine g ⟨⟨w.source,?_⟩,?_⟩
  · intro i A l
    have u := e.typed.vars (h l)
    rwa [sub_ren] at u
  · intro i A l
    have u := e.vars (h l)
    rwa [sub_ren] at u

def Parts (K : Class P) (Γ : List (Tm S)) (m : Tm S) :=
  ∀ {A B}, m = pi A B → ∃ s t u, P.rule s t u ∧ D P Γ A (sort s) ∧
    Good K Γ A (sort s) ∧ Good K (A :: Γ) B (sort t)

private theorem partsWk (p : Parts K Γ m) (hx : R P Γ X (sort s)) :
    Parts K (X :: Γ) (m.ren Nat.succ) := by
  intro A B e
  cases m with
  | pi A B =>
    change pi _ _ = _ at e
    cases e
    obtain ⟨s,t,u,r,d,i,j⟩ := p rfl
    have w : Emb Γ (X :: Γ) Nat.succ := fun h => .succ h
    exact ⟨s,t,u,r,.wk d (Subject.sound hx),move i w,move j (underEmb w)⟩
  | _ => cases e

/-- As in Spines, keep the formation subproofs for an empty test
    under a lambda. Only the class at the abstract assignment is used. -/
theorem fundamental (k : Model K) (h : R P Γ m T) : Good K Γ m T ∧ Parts K Γ m := by
  induction h with
  | ax a =>
    refine ⟨?_, fun e => by cases e⟩
    intro w σ e
    refine k.sort _ _ ?_
    intro U r
    cases r.fromSort
    exact ⟨_,_,.refl,.refl,w.ok.sorts a⟩
  | start =>
    refine ⟨?_,fun e => by cases e⟩
    intro w σ e; exact e.vars .zero
  | wk _ hx i _ =>
    exact ⟨move i.1 (fun g => .succ g),partsWk i.2 hx⟩
  | prod d _ rule i j =>
    refine ⟨formation k (Subject.sound d) i.1 j.1 rule,?_⟩
    intro A B e; cases e
    exact ⟨_,_,_,rule,Subject.sound d,i.1,j.1⟩
  | abs _ p i j =>
    obtain ⟨_,_,_,r,d,ga,gB⟩ := j.2 rfl
    exact ⟨abstraction k (Subject.sound p) d ga gB r i.1,fun e => by cases e⟩
  | app df da i j =>
    exact ⟨application k (Subject.sound df) (Subject.sound da) i.1 j.1,fun e => by cases e⟩
  | conv bad => cases bad
  | reduce _ _ r i =>
    refine ⟨?_,i.2⟩
    intro w σ e
    exact k.change (i.1 e) (.red .refl) (.red (r.sub σ))

theorem response (k : Model K) (h : R P Γ m T) : Handles P Γ m T := by
  have v := valid h
  have u := (fundamental k h).1 (identity k v)
  change K ⟨base v,(m.sub var).sub var,T.sub var⟩ at u
  simp only [sub_id] at u
  have a : Handles P Γ m (T.sub var) := k.handles u
  rw [sub_id] at a
  exact @a

theorem sufficient (k : Model K) : EP P := by
  apply Repair.sufficient
  intro Γ A B C s p r
  obtain ⟨_,_,d,g,x⟩ := Pair.form p
  obtain ⟨_,_,e,q,h⟩ := response k g r
  cases q.fromSort
  exact ⟨_,_,e,.prod d h x⟩

end FrontierResearch.InertModel
