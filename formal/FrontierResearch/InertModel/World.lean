import FrontierResearch.InertModel.Validity
import FrontierResearch.FamilyRoute

namespace FrontierResearch.InertModel
open Tm Regular Root Spines RuleColour FamilyRoute
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)} {ρ τ κ η : Nat → Nat}
  {T U A B m n f a : Tm S} {e : Values S} {v : Value S} {s : S}

/-- The actual context is valid in R. The abstract source uses only D. -/
structure World (P : Spec S) where
  src : List (Tm S)
  tgt : List (Tm S)
  env : Values S
  source : Valid P .ordinary src
  ok : Valid P .only tgt
  typed : MapTo P .ordinary src tgt (raw env)
  sound : Sound P env

variable {w x y : World P}

/-- The abstract and actual contexts need not grow together. -/
structure Later (w x : World P) (ρ τ : Nat → Nat) : Prop where
  abs : ∀ {m T}, D P w.src m T → D P x.src (m.ren ρ) (T.ren ρ)
  act : Future P w.tgt x.tgt τ
  env : ∀ i, x.env (ρ i) = (w.env i).move τ

theorem Later.refl (w : World P) : Later w w id id where
  abs d := by simpa only [renId] using d
  act := same w.ok
  env i := (w.env i).once.symm

theorem Later.trans (l : Later w x ρ τ) (r : Later x y κ η) :
    Later w y (κ ∘ ρ) (η ∘ τ) where
  abs d := by simpa only [ren_ren, Function.comp_def] using r.abs (l.abs d)
  act := follow l.act r.act
  env i := by rw [Function.comp_apply, r.env, l.env, Value.twice]

theorem Later.rawEq (l : Later w x ρ τ) (T : Tm S) :
    (T.ren ρ).sub (raw x.env) = (T.sub (raw w.env)).ren τ := by
  rw [sub_ren, ren_sub]
  apply congrArg (fun g => T.sub g)
  funext i; exact congrArg Value.tm (l.env i)

theorem Later.evalEq (l : Later w x ρ τ) (T : Tm S) :
    eval P (T.ren ρ) x.env = (eval P T w.env).move τ := by
  rw [before, ← after]
  exact congrArg (eval P T) (funext l.env)

theorem Later.member (l : Later w x ρ τ) (g : Member P w.env w.tgt m T) :
    Member P x.env x.tgt (m.ren τ) (T.ren ρ) := by
  rw [Member, l.evalEq]
  exact (validEval T w.sound).future g l.act

theorem Later.rep (l : Later w x ρ τ) (g : AtSort P w.src T s) :
    AtSort P x.src (T.ren ρ) s := by
  obtain ⟨_,c,d⟩ := g
  exact ⟨_,convRen c ρ,l.abs d⟩

def base (h : Valid P .only Γ) : World P where
  src := Γ
  tgt := Γ
  env := fun i => full P (var i)
  source := ⟨fun r => Subject.sound (h.sorts r), fun r => Subject.sound (h.vars r)⟩
  ok := h
  typed := ⟨⟨fun r => Subject.sound (h.sorts r), fun r => Subject.sound (h.vars r)⟩, by
    intro i T g
    change D P Γ (var i) (T.sub var)
    rw [sub_id]; exact Subject.sound (h.vars g)⟩
  sound := fun _ => fullOK _ _

def shift (w : World P) (r : Future P w.tgt Δ τ) : World P where
  src := w.src
  tgt := Δ
  env := moved w.env τ
  source := w.source
  ok := r.valid
  typed := ⟨⟨fun a => Subject.sound (r.valid.sorts a), fun a => Subject.sound (r.valid.vars a)⟩, by
    intro i T g
    have h := r.ordinary (w.typed.vars g)
    rw [ren_sub] at h
    exact h⟩
  sound := w.sound.shift τ

theorem shiftLater (r : Future P w.tgt Δ τ) : Later w (shift w r) id τ where
  abs d := by simp only [renId]; exact d
  act := r
  env _ := rfl

/-- Give a new abstract variable an actual value and any candidate. -/
def bind (w : World P) (h : D P w.src A (sort s))
    (d : D P w.tgt v.tm (A.sub (raw w.env))) (c : Candidate P v) : World P where
  src := A :: w.src
  tgt := w.tgt
  env := add w.env v
  source := w.source.extend h
  ok := w.ok
  typed := ⟨w.typed.valid, by
    intro i T g
    cases g with
    | zero => rw [sub_ren]; exact d
    | succ k => rw [sub_ren]; exact w.typed.vars k⟩
  sound := w.sound.added c

theorem bindLater (h : D P w.src A (sort s))
    (d : D P w.tgt v.tm (A.sub (raw w.env))) (c : Candidate P v) :
    Later w (bind w h d c) Nat.succ id where
  abs b := .wk b h
  act := same w.ok
  env i := (w.env i).once.symm

def Cold (P : Spec S) (Γ : List (Tm S)) (T X : Tm S) :=
  Conv T X ∧ ∃ s, D P Γ X (sort s) ∧ Inert P s

variable {X Y : Tm S}

theorem Cold.change (h : Cold P Γ T X) (c : Conv T U) : Cold P Γ U X :=
  ⟨c.symm.trans h.1, h.2⟩

theorem Cold.move (h : Cold P w.src T X) (l : Later w x ρ τ) :
    Cold P x.src (T.ren ρ) (X.ren ρ) := by
  obtain ⟨c,s,d,i⟩ := h
  exact ⟨convRen c ρ, s, l.abs d, i⟩

theorem Cold.down (h : Cold P Γ T X) : Red T X := by
  obtain ⟨c,_,d,i⟩ := h
  exact (bare d i).down c

theorem Cold.unique (h : Cold P Γ T X) (j : Cold P Γ T Y) : X = Y := by
  obtain ⟨c,_,d,i⟩ := h
  exact ((bare d i).fixed (j.change c).down).symm

end FrontierResearch.InertModel
