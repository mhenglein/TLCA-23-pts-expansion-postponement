import FrontierResearch.DelayedTreeProjection

namespace FrontierResearch.DelayedTree
open Tm TypeChange Regular
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)}
  {m n a b A B T U X Y : Tm S} {s t : S} {σ : Nat → Tm S} {K : Nat → Prop}

variable {d₀ : Option Nat}

/-- Outside the selected subterms only variables in K may occur.
    All other images require just ordinary typing. -/
structure Environment (d₀ : Option Nat) (P : Spec S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) (K : Nat → Prop) : Prop where
  ok : Valid P .only Δ
  ordinary : MapTo P .ordinary Γ Δ σ
  get : ∀ {i A}, Lookup Γ i A → K i → ∃ X, Scoped d₀ σ K A X ∧ R P Δ (σ i) X

private theorem Environment.tail (e : Environment d₀ P (A :: Γ) Δ σ K) :
    Environment d₀ P Γ Δ (fun i => σ (i+1)) (fun i => K (i+1)) where
  ok := e.ok
  ordinary := Regular.tail e.ordinary
  get l k := by
    obtain ⟨_,p,g⟩ := e.get (.succ l) k
    exact ⟨_,p.pull,g⟩

private theorem Environment.up (e : Environment d₀ P Γ Δ σ K) (d : R P Γ A (sort s))
    (c : Scoped d₀ σ K A X) (h : R P Δ X (sort t)) :
    Environment (deeper d₀) P (A :: Γ) (X :: Δ) (lift σ) (more K) where
  ok := e.ok.extend h
  ordinary := by
    have y := Subject.sound h
    refine ⟨(valid y).extend y, ?_⟩
    intro i B l
    cases l with
    | zero =>
      rw [sub_ren_succ]
      have x := transport (Subject.sound d) e.ordinary
      exact .conv rfl (.start y) (.wk x y) (.symm (.red (c.red.ren _)))
    | succ l => rw [sub_ren_succ]; exact .wk (e.ordinary.vars l) y
  get l k := by
    cases l with
    | zero => exact ⟨_,c.up,.start h⟩
    | succ l =>
      obtain ⟨_,p,g⟩ := e.get l k
      exact ⟨_,p.up,.wk g h⟩

private theorem treeCase (d : R P Γ m T) (e : Environment d₀ P Γ Δ σ K)
    (r : Red (m.sub σ) n) (t : Tree n) : ∃ U, Scoped d₀ σ K T U ∧ R P Δ n U := by
  have w := transport (Subject.sound d) e.ordinary
  obtain ⟨_,p,g⟩ := t.restore e.ok (Subject.reduction w r)
  exact ⟨_,.tree p .leaf,g⟩

private theorem atSort (h : ∃ U, Scoped d₀ σ K (sort s) U ∧ R P Δ n U) : R P Δ n (sort s) := by
  obtain ⟨_,p,g⟩ := h
  cases p; exact g

private theorem idRen (u : Tm S) : u.ren id = u := by
  rw [ren_as_sub]; exact sub_id u

/-- The argument need only be typable in D at the written annotation. -/
theorem Environment.entered (e : Environment d₀ P Γ Δ σ K) (d : D P Γ a A) :
    Environment d₀ P (A :: Γ) Δ (enter σ a) (skip K) where
  ok := e.ok
  ordinary := by
    refine ⟨e.ordinary.valid, ?_⟩
    intro i B l
    cases l with
    | zero => rw [enterInst,inst_ren_succ]; exact transport d e.ordinary
    | succ g => rw [enterInst,inst_ren_succ]; exact e.ordinary.vars g
  get l k := by
    cases l with
    | zero => cases k
    | succ l =>
      obtain ⟨_,p,g⟩ := e.get l k
      have u := p.ren (ρ := Nat.succ) (κ := id) (τ := enter σ a) (L := skip K)
        (fun _ => (idRen _).symm) (fun _ x => x) (Admits.ident d₀)
      rw [idRen] at u
      exact ⟨_,u,g⟩

private theorem keptShift (c : Scoped d₀ σ K A X) (v : Tm S) :
    Scoped d₀ (push σ v) (more K) (A.ren Nat.succ) X := by
  have u := c.ren (ρ := Nat.succ) (κ := id) (τ := push σ v) (L := more K)
    (fun _ => (idRen _).symm) (fun _ x => x) (Admits.ident d₀)
  rwa [idRen] at u

/-- A retained argument has a fresh R derivation at the transformed
    domain. No R sorting of the untransformed image is required. -/
theorem Environment.kept (e : Environment d₀ P Γ Δ σ K) (p : R P Γ A (sort s))
    (c : Scoped d₀ σ K A T) (h : R P Δ b T) :
    Environment d₀ P (A :: Γ) Δ (push σ b) (more K) where
  ok := e.ok
  ordinary := by
    refine ⟨e.ordinary.valid, ?_⟩
    intro i B l
    cases l with
    | zero =>
      rw [pushInst,sub_ren_succ,inst_ren_succ]
      have x := transport (Subject.sound p) e.ordinary
      exact .conv rfl (Subject.sound h) x (.symm (.red c.red))
    | succ g =>
      rw [pushInst,sub_ren_succ,inst_ren_succ]
      exact e.ordinary.vars g
  get l k := by
    cases l with
    | zero => exact ⟨_, keptShift c b, h⟩
    | succ l =>
      obtain ⟨_,p,g⟩ := e.get l k
      exact ⟨_,keptShift p b,g⟩

private def Works (P : Spec S) (Γ : List (Tm S)) (m T : Tm S) :=
  ∀ {d₀ Δ σ K n}, Environment d₀ P Γ Δ σ K → Scoped d₀ σ K m n → ∃ U, Scoped d₀ σ K T U ∧ R P Δ n U

private theorem Works.rename {Ξ : List (Tm S)} {ρ : Nat → Nat} (w : Works P Γ m T)
    (j : ∀ {i X}, Lookup Γ i X → Lookup Ξ (ρ i) (X.ren ρ)) :
    Works P Ξ (m.ren ρ) (T.ren ρ) := by
  intro d₀ Δ σ K n e c
  have v : Environment d₀ P Γ Δ (fun i => σ (ρ i)) (fun i => K (ρ i)) := by
    refine ⟨e.ok, ⟨e.ordinary.valid,?_⟩,?_⟩
    · intro i X l
      rw [← sub_ren]; exact e.ordinary.vars (j l)
    · intro i X l k
      obtain ⟨_,p,g⟩ := e.get (j l) k
      exact ⟨_,p.pull,g⟩
  obtain ⟨_,p,g⟩ := w v c.pull
  have z := p.ren (ρ := ρ) (κ := id) (τ := σ) (L := K)
    (fun _ => (idRen _).symm) (fun _ x => x) (Admits.ident d₀)
  rw [idRen] at z
  exact ⟨_,z,g⟩

private theorem underWeak {L : Tm S} {i : Nat} (l : Lookup (A :: Γ) i T) :
    Lookup (A.ren Nat.succ :: L :: Γ) (under Nat.succ i) (T.ren (under Nat.succ)) := by
  have f (u : Tm S) : (u.ren Nat.succ).ren (under Nat.succ) =
      (u.ren Nat.succ).ren Nat.succ := by rw [ren_ren,ren_ren]; rfl
  cases l with
  | zero => rw [f]; exact .zero
  | succ g => rw [f]; exact .succ (.succ g)

/-- Keep the product domain available before changing the body.
    Keep a lambda's original body available when its call is selected. -/
private structure Result (P : Spec S) (Γ : List (Tm S)) (m T : Tm S) : Prop where
  whole : Works P Γ m T
  front : ∀ {d₀ A B Δ σ K X}, m = pi A B → Environment d₀ P Γ Δ σ K → Scoped d₀ σ K A X →
    ∃ s, R P Δ X (sort s)
  body : ∀ {A b}, m = lam A b → ∃ B s, Red (pi A B) T ∧ R P Γ A (sort s) ∧
    Works P (A :: Γ) b B

private theorem pass (w : Works P Γ m T) (r : Red T U) : Works P Γ m U := by
  intro d₀ Δ σ K n e c
  obtain ⟨_,p,g⟩ := w e c
  obtain ⟨_,q,t⟩ := p.project r
  exact ⟨_,q,.reduce rfl g t⟩

private theorem held (d : R P Γ a X) (h : Result P Γ (lam A b) (pi X Y))
    (e : Environment d₀ P Γ Δ σ K) (c : Scoped d₀ (enter σ a) (skip K) b n) :
    ∃ U, Scoped d₀ σ K (Y.inst a) U ∧ R P Δ n U := by
  obtain ⟨_,_,r,v,w⟩ := h.body rfl
  obtain ⟨_,_,eq,l,k⟩ := r.pi_inv
  cases eq
  have m := Has.conv rfl (Subject.sound d) (Subject.sound v) (.symm (.red l))
  obtain ⟨_,p,g⟩ := pass w k (e.entered m) c
  exact ⟨_,p.drop,g⟩

private theorem live {v : Tm S} (w : Works P Γ a X)
    (h : Result P Γ (lam A b) (pi X Y)) (e : Environment d₀ P Γ Δ σ K)
    (d : Scoped d₀ σ K A T) (t : Stable d₀ T) (u : Scoped d₀ σ K a v)
    (c : Scoped d₀ (push σ v) (more K) b n) : ∃ U, Scoped d₀ σ K (Y.inst a) U ∧ R P Δ n U := by
  obtain ⟨_,_,r,p,f⟩ := h.body rfl
  obtain ⟨_,_,eq,l,k⟩ := r.pi_inv
  cases eq
  obtain ⟨_,q,j⟩ := w e u
  obtain ⟨_,s,y⟩ := Conv.join ((Conv.red ((l.sub σ).trans q.red)).symm.trans (.red d.red))
  cases t.normal y
  obtain ⟨_,g,z⟩ := pass f k (e.kept p d (.reduce rfl j s)) c
  exact ⟨_,g.release u,z⟩

private theorem transfer (d : R P Γ m T) : Result P Γ m T := by
  induction d with
  | ax g =>
    constructor
    · intro d₀ Δ σ K n e c
      cases c; exact ⟨_,.sort,e.ok.sorts g⟩
    · intro _ _ _ _ _ _ _ bad; cases bad
    · intro _ _ bad; cases bad
  | start g =>
    constructor
    · intro d₀ Δ σ K n e c
      cases c with
      | keep k => exact e.get .zero k
      | atVar r t => exact treeCase (.start g) e r t
    · intro _ _ _ _ _ _ _ bad; cases bad
    · intro _ _ bad; cases bad
  | @wk _ m _ _ _ _ hd i _ =>
    refine ⟨Works.rename (ρ := Nat.succ) i.whole (fun l => .succ l),?_,?_⟩
    · intro d₀ A B Δ σ K X eq e c
      cases m with
      | pi A B =>
        change pi _ _ = pi _ _ at eq
        cases eq
        exact i.front rfl e.tail c.pull
      | _ => cases eq
    · intro A b eq
      cases m with
      | lam A b =>
        change lam _ _ = lam _ _ at eq
        cases eq
        obtain ⟨_,_,r,v,w⟩ := i.body rfl
        exact ⟨_,_,r.ren Nat.succ,.wk v hd,Works.rename w underWeak⟩
      | _ => cases eq
  | prod d _ rule i j =>
    constructor
    · intro d₀ Δ σ K n e c
      cases c with
      | pi x y =>
        have g := atSort (i.whole e x)
        exact ⟨_,.sort,.prod g (atSort (j.whole (e.up d x g) y)) rule⟩
    · intro d₀ A B Δ σ K X eq e c
      cases eq; exact ⟨_,atSort (i.whole e c)⟩
    · intro _ _ bad; cases bad
  | abs _ p i j =>
    constructor
    · intro d₀ Δ σ K n e c
      cases c with
      | lam x y =>
        obtain ⟨_,d⟩ := domain p
        obtain ⟨_,h⟩ := j.front rfl e x
        obtain ⟨_,u,g⟩ := i.whole (e.up d x h) y
        exact ⟨_,.pi x u,.abs g (atSort (j.whole e (.pi x u)))⟩
    · intro _ _ _ _ _ _ _ bad; cases bad
    · intro A b eq
      cases eq
      obtain ⟨_,d⟩ := domain p
      exact ⟨_,_,.refl,d,i.whole⟩
  | app df da i j =>
    constructor
    · intro d₀ Δ σ K n e c
      cases c with
      | app x y =>
        obtain ⟨_,p,g⟩ := i.whole e x
        cases p with
        | pi l w =>
          obtain ⟨_,u,h⟩ := j.whole e y
          obtain ⟨_,r,t⟩ := Conv.join ((Conv.red l.red).symm.trans (.red u.red))
          exact ⟨_,w.inst y,.app (.reduce rfl g (.pi r .refl)) (.reduce rfl h t)⟩
      | atApp r t => exact treeCase (.app df da) e r t
      | call v => exact held da i e v
      | useArg p t u v => exact live j.whole i e p t u v
    · intro _ _ _ _ _ _ _ bad; cases bad
    · intro _ _ bad; cases bad
  | reduce _ _ r i =>
    refine ⟨pass i.whole r,i.front,?_⟩
    intro A b eq
    obtain ⟨_,_,l,d,w⟩ := i.body eq
    exact ⟨_,_,l.trans r,d,w⟩
  | conv bad => cases bad

theorem scopedReplace (d : R P Γ m T) (e : Environment d₀ P Γ Δ σ K) (c : Scoped d₀ σ K m n) :
    ∃ U, Scoped d₀ σ K T U ∧ R P Δ n U := (transfer d).whole e c

theorem scopedSorted (d : R P Γ m (sort s)) (e : Environment d₀ P Γ Δ σ K)
    (c : Scoped d₀ σ K m n) : R P Δ n (sort s) := atSort (scopedReplace d e c)

abbrev Images (P : Spec S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S) (K : Nat → Prop) :=
  Environment none P Γ Δ σ K

theorem Images.entered (e : Images P Γ Δ σ K) (d : D P Γ a A) :
    Images P (A :: Γ) Δ (enter σ a) (skip K) := Environment.entered e d

theorem Images.kept (e : Images P Γ Δ σ K) (p : R P Γ A (sort s))
    (c : Fits σ K A T) (h : R P Δ b T) :
    Images P (A :: Γ) Δ (push σ b) (more K) := Environment.kept e p c h

theorem replace (d : R P Γ m T) (e : Images P Γ Δ σ K) (c : Fits σ K m n) :
    ∃ U, Fits σ K T U ∧ R P Δ n U := scopedReplace d e c

theorem sorted (d : R P Γ m (sort s)) (e : Images P Γ Δ σ K) (c : Fits σ K m n) :
    R P Δ n (sort s) := atSort (replace d e c)

end FrontierResearch.DelayedTree
