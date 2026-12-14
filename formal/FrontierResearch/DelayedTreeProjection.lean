import FrontierResearch.DelayedTree

namespace FrontierResearch.DelayedTree
open Tm TypeChange
universe u
variable {S : Type u} {m n a b A B T U X Y : Tm S} {s : S}
  {σ τ δ ε : Nat → Tm S} {K L : Nat → Prop} {ρ κ : Nat → Nat}

variable {d₀ d₁ : Option Nat}

/-- The two routes around a substitution square can differ by conversion.
    For a retained variable the new syntax must also fit. -/
private structure Square (d₁ : Option Nat) (σ τ δ ε : Nat → Tm S) (K L : Nat → Prop) : Prop where
  all : ∀ i, Conv ((δ i).sub τ) ((σ i).sub ε)
  kept : ∀ i, K i → Scoped d₁ τ L (δ i) ((σ i).sub ε)

private theorem Square.up (x : Square d₁ σ τ δ ε K L) :
    Square (deeper d₁) (lift σ) (lift τ) (lift δ) (lift ε) (more K) (more L) := by
  constructor
  · rintro (_|i)
    · exact .red .refl
    simp only [lift,sub_ren_succ]
    obtain ⟨_,l,r⟩ := (x.all i).join
    exact .trans (.red (l.ren _)) (.symm (.red (r.ren _)))
  · rintro (_|i) k
    · exact .keep trivial
    simp only [lift,sub_ren_succ]
    exact (x.kept i k).up

private theorem agree {α β : Nat → Tm S} (m : Tm S) (h : ∀ i, Conv (α i) (β i)) :
    Conv (m.sub α) (m.sub β) := by
  have up {α β : Nat → Tm S} (h : ∀ i, Conv (α i) (β i)) :
      ∀ i, Conv (lift α i) (lift β i) := by
    rintro (_|i)
    · exact .red .refl
    obtain ⟨_,l,r⟩ := (h i).join
    exact .trans (.red (l.ren _)) (.symm (.red (r.ren _)))
  induction m generalizing α β with
  | var => exact h _
  | sort => exact .red .refl
  | app _ _ i j =>
    obtain ⟨_,x,y⟩ := (i h).join
    obtain ⟨_,p,q⟩ := (j h).join
    exact .trans (.red (.app x p)) (.symm (.red (.app y q)))
  | lam _ _ i j =>
    obtain ⟨_,x,y⟩ := (i h).join
    obtain ⟨_,p,q⟩ := (j (up h)).join
    exact .trans (.red (.lam x p)) (.symm (.red (.lam y q)))
  | pi _ _ i j =>
    obtain ⟨_,x,y⟩ := (i h).join
    obtain ⟨_,p,q⟩ := (j (up h)).join
    exact .trans (.red (.pi x p)) (.symm (.red (.pi y q)))

private theorem Square.map (x : Square d₁ σ τ δ ε K L) (m : Tm S) :
    Conv ((m.sub δ).sub τ) ((m.sub σ).sub ε) := by
  rw [sub_sub,sub_sub]
  exact agree m x.all

private theorem noShift (m : Tm S) : m.ren id = m := by
  rw [ren_as_sub]; exact sub_id m

private theorem Square.skipper (x : Square d₁ σ τ δ ε K L) (a : Tm S) :
    Square d₁ (enter σ a) (enter τ (a.sub δ)) (lift δ) ε (skip K) (skip L) := by
  constructor
  · rintro (_|i)
    · exact x.map a
    rw [lift,enterInst,inst_ren_succ]
    exact x.all i
  · rintro (_|i) k
    · cases k
    have t := (x.kept i k).ren (ρ := Nat.succ) (κ := id) (τ := enter τ (a.sub δ))
      (L := skip L) (fun _ => (noShift _).symm) (fun _ p => p) (Admits.ident d₁)
    rwa [noShift] at t

private theorem Square.pushing (x : Square d₁ σ τ δ ε K L) (v : Tm S) :
    Square d₁ (push σ v) (push τ (v.sub ε)) (lift δ) ε (more K) (more L) := by
  constructor
  · rintro (_|i)
    · exact .red .refl
    rw [lift,pushInst,sub_ren_succ, inst_ren_succ]
    exact x.all i
  · rintro (_|i) k
    · exact .keep trivial
    have t := (x.kept i k).ren (ρ := Nat.succ) (κ := id) (τ := push τ (v.sub ε))
      (L := more L) (fun _ => (noShift _).symm) (fun _ p => p) (Admits.ident d₁)
    rwa [noShift] at t

private theorem acrossTree (r : Red (m.sub σ) n) (t : Tree n)
    (x : Square d₁ σ τ δ ε K L) : Scoped d₁ τ L (m.sub δ) (n.sub ε) := by
  obtain ⟨_,p,q⟩ := ((x.map m).trans (.red (r.sub ε))).join
  rw [t.closed] at q ⊢
  cases t.normal q
  exact .tree p t

/-- The square only needs closure under lifting and transport of
    stability. The image assumptions on the source side stay unchanged. -/
structure MapRule (S : Type u) where
  rel : Option Nat → Option Nat → (Nat → Tm S) → Prop
  up : ∀ {d e σ}, rel d e σ → rel (deeper d) (deeper e) (lift σ)
  keep : ∀ {d e σ T}, rel d e σ → Stable d T → Stable e (T.sub σ)

private theorem substOf (M : MapRule S) (c : Scoped d₀ σ K m n) (x : Square d₁ σ τ δ ε K L)
    (z : M.rel d₀ d₁ ε) :
    Scoped d₁ τ L (m.sub δ) (n.sub ε) := by
  induction c generalizing d₁ τ δ ε L with
  | keep p => exact x.kept _ p
  | sort => exact .sort
  | app _ _ i j => exact .app (i x z) (j x z)
  | lam _ _ i j => exact .lam (i x z) (j x.up (M.up z))
  | pi _ _ i j => exact .pi (i x z) (j x.up (M.up z))
  | atVar r t => exact acrossTree r t x
  | atApp r t => exact acrossTree r t x
  | call _ i => exact .call (i (x.skipper _) z)
  | useArg _ t _ _ i j k =>
    exact .useArg (i x z) (M.keep z t) (j x z) (k (x.pushing _) z)

private theorem subst (c : Scoped d₀ σ K m n) (x : Square d₁ σ τ δ ε K L)
    (z : Admits d₀ d₁ ε) : Scoped d₁ τ L (m.sub δ) (n.sub ε) :=
  substOf ⟨Admits,fun h => Admits.lifted h,fun h t => Stable.sub t h⟩ c x z

theorem Scoped.inst (c : Scoped (deeper d₀) (lift σ) (more K) m n) (h : Scoped d₀ σ K a b) :
    Scoped d₀ σ K (m.inst a) (n.inst b) := by
  apply subst c (δ := single a) (ε := single b) _ (Admits.plug d₀ b)
  constructor
  · rintro (_|i)
    · exact .red h.red
    change Conv (σ i) (((σ i).ren Nat.succ).inst b)
    rw [inst_ren_succ]; exact .red .refl
  · rintro (_|i) k
    · exact h
    change Scoped d₀ σ K (var i) (((σ i).ren Nat.succ).inst b)
    rw [inst_ren_succ]; exact .keep k

theorem Scoped.drop (c : Scoped d₀ (enter σ a) (skip K) m n) :
    Scoped d₀ σ K (m.inst a) n := by
  have h : Square d₀ (enter σ a) σ (single a) var (skip K) K := by
    constructor
    · intro i; rw [sub_id]; cases i <;> exact .red .refl
    · intro i k; rw [sub_id]; cases i
      · cases k
      · exact .keep k
  simpa only [Tm.inst,sub_id] using subst c h (Admits.ident _)

theorem Scoped.release (c : Scoped d₀ (push σ b) (more K) m n) (g : Scoped d₀ σ K a b) :
    Scoped d₀ σ K (m.inst a) n := by
  have h : Square d₀ (push σ b) σ (single a) var (more K) K := by
    constructor
    · intro i; rw [sub_id]; cases i
      · exact .red g.red
      · exact .red .refl
    · intro i k; rw [sub_id]; cases i
      · exact g
      · exact .keep k
  simpa only [Tm.inst,sub_id] using subst c h (Admits.ident _)

private theorem underRed (h : ∀ i, Red (σ i) (τ i)) : ∀ i, Red (lift σ i) (lift τ i) := by
  rintro (_|i)
  · exact .refl
  exact (h i).ren _

private theorem point (m : Tm S) (h : ∀ i, Red (σ i) (τ i)) :
    Red (m.sub σ) (m.sub τ) := by
  induction m generalizing σ τ with
  | var => exact h _
  | sort => exact .refl
  | app _ _ i j => exact .app (i h) (j h)
  | pi _ _ i j => exact .pi (i h) (j (underRed h))
  | lam _ _ i j => exact .lam (i h) (j (underRed h))

private theorem raised (h : ∀ i, Red (σ i) (τ i)) (g : Red a b) :
    ∀ i, Red (push σ a i) (push τ b i) := by
  rintro (_|i)
  · exact g
  exact h i

/-- Project a source parallel round while also reducing the images.
    A retained argument can change here before entering the body. -/
private theorem cross (c : Scoped d₀ σ K m n) (r : Par m X) (e : ∀ i, Red (σ i) (τ i)) :
    ∃ Y, Scoped d₀ τ K X Y ∧ Red n Y := by
  induction c generalizing X τ with
  | keep g => cases r; exact ⟨_, .keep g, e _⟩
  | atVar p t =>
    cases r
    obtain ⟨_,g,h⟩ := Conv.join ((Conv.red (e _)).symm.trans (.red p))
    cases t.normal h
    exact ⟨_,.atVar g t,.refl⟩
  | sort => cases r; exact ⟨_, .sort, .refl⟩
  | pi _ _ i j =>
    cases r with
    | pi l k =>
      obtain ⟨_,g,x⟩ := i l e
      obtain ⟨_,h,y⟩ := j k (underRed e)
      exact ⟨_, .pi g h, .pi x y⟩
  | lam _ _ i j =>
    cases r with
    | lam l k =>
      obtain ⟨_,g,x⟩ := i l e
      obtain ⟨_,h,y⟩ := j k (underRed e)
      exact ⟨_, .lam g h, .lam x y⟩
  | app _ _ i j =>
    cases r with
    | app l k =>
      obtain ⟨_,g,x⟩ := i l e
      obtain ⟨_,h,y⟩ := j k e
      exact ⟨_, .app g h, .app x y⟩
    | beta l k =>
      obtain ⟨_,g,x⟩ := i (.lam (.id _) l) e
      obtain ⟨_,h,y⟩ := j k e
      cases g with
      | lam _ w => exact ⟨_,w.inst h,(Red.app x y).trans .beta⟩
  | call _ i =>
    cases r with
    | app l k =>
      cases l with
      | lam _ u =>
        obtain ⟨_,p,q⟩ := i u (raised e ((point _ e).trans (k.red.sub _)))
        exact ⟨_,.call p,q⟩
    | beta l k =>
      obtain ⟨_,p,q⟩ := i l (raised e ((point _ e).trans (k.red.sub _)))
      exact ⟨_,p.drop,q⟩
  | useArg _ t _ _ i j k =>
    cases r with
    | app l y =>
      cases l with
      | lam d u =>
        obtain ⟨_,p,q⟩ := i d e
        cases t.normal q
        obtain ⟨_,g,w⟩ := j y e
        obtain ⟨_,a,b⟩ := k u (raised e w)
        exact ⟨_,.useArg p t g a,b⟩
    | beta l y =>
      obtain ⟨_,g,w⟩ := j y e
      obtain ⟨_,a,b⟩ := k l (raised e w)
      exact ⟨_,a.release g,b⟩
  | atApp p t =>
    have w := (point _ e).trans (r.red.sub _)
    obtain ⟨_,g,h⟩ := Conv.join ((Conv.red w).symm.trans (.red p))
    cases t.normal h
    exact ⟨_,.tree g t,.refl⟩

theorem Scoped.project (c : Scoped d₀ σ K m n) (r : Red m X) :
    ∃ Y, Scoped d₀ σ K X Y ∧ Red n Y := by
  apply r.preserve (Q := fun z => ∃ y, Scoped d₀ σ K z y ∧ Red n y) _ ⟨_,c,.refl⟩
  rintro _ _ ⟨_,g,d⟩ p
  obtain ⟨_,h,v⟩ := cross g p (fun _ => .refl)
  exact ⟨_,h,d.trans v⟩

theorem Scoped.all (σ : Nat → Tm S) (k : ∀ i, K i) (m : Tm S) : Scoped d₀ σ K m (m.sub σ) := by
  have up {K : Nat → Prop} (k : ∀ i, K i) : ∀ i, more K i := by
    rintro (_|i)
    · trivial
    exact k _
  induction m generalizing d₀ σ K with
  | var => exact .keep (k _)
  | sort => exact .sort
  | app _ _ i j => exact .app (i _ k) (j _ k)
  | lam _ _ i j => exact .lam (i _ k) (j _ (up k))
  | pi _ _ i j => exact .pi (i _ k) (j _ (up k))

/-- Output substitution is restricted only on the earlier variables. -/
abbrev AtLevel (d : Option Nat) (m n : Tm S) := Scoped d var (fun _ => True) m n

theorem AtLevel.refl (d : Option Nat) (m : Tm S) : AtLevel d m m := by
  simpa only [sub_id] using Scoped.all (d₀ := d) (K := fun _ => True) var (fun _ => trivial) m

theorem AtLevel.reduction (c : AtLevel d₀ m n) : Red m n := by
  simpa only [sub_id] using c.red

theorem AtLevel.sub (c : AtLevel d₀ m n) (h : Admits d₀ d₁ σ) :
    AtLevel d₁ (m.sub σ) (n.sub σ) := by
  apply subst c _ h
  constructor
  · intro i; rw [sub_id]; exact .red .refl
  · intro i _; exact AtLevel.refl _ _

theorem Scoped.fill (c : Scoped d₀ σ K m n) : AtLevel d₀ (m.sub σ) n := by
  have g : Square d₀ σ var σ var K (fun _ => True) := by
    constructor
    · intro i; exact .red .refl
    · intro i _; rw [sub_id]; exact AtLevel.refl _ _
  simpa only [sub_id] using subst c g (Admits.ident _)

theorem Fits.inst (c : Fits (lift σ) (more K) m n) (h : Fits σ K a b) :
    Fits σ K (m.inst a) (n.inst b) := Scoped.inst c h

theorem Fits.drop (c : Fits (enter σ a) (skip K) m n) :
    Fits σ K (m.inst a) n := Scoped.drop c

theorem Fits.release (c : Fits (push σ b) (more K) m n) (g : Fits σ K a b) :
    Fits σ K (m.inst a) n := Scoped.release c g

theorem Fits.project (c : Fits σ K m n) (r : Red m X) :
    ∃ Y, Fits σ K X Y ∧ Red n Y := Scoped.project c r

theorem Fits.all (σ : Nat → Tm S) (k : ∀ i, K i) (m : Tm S) : Fits σ K m (m.sub σ) :=
  Scoped.all σ k m

/-- No initial binders are skipped. A derivation chooses its own calls. -/
abbrev Cover (m n : Tm S) := Fits var (fun _ => True) m n

theorem Cover.refl (m : Tm S) : Cover m m := AtLevel.refl none m

theorem Cover.reduction (c : Cover m n) : Red m n := AtLevel.reduction c

theorem Cover.sub (c : Cover m n) (σ : Nat → Tm S) : Cover (m.sub σ) (n.sub σ) :=
  AtLevel.sub (d₀ := none) (d₁ := none) c trivial

theorem Cover.includes (c : Change m n) : Cover m n := by
  have k : more (fun _ => True) = (fun _ => True) := by funext i; cases i <;> rfl
  have v : lift (var : Nat → Tm S) = var := by funext i; cases i <;> rfl
  induction c with
  | var => exact .keep trivial
  | sort => exact .sort
  | app _ _ i j => exact .app i j
  | lam _ _ i j => exact .lam i (by rw [k,v]; exact j)
  | pi _ _ i j => exact .pi i (by rw [k,v]; exact j)
  | hit r t => exact .tree (by rw [sub_id]; exact r) t

theorem Fits.fill (c : Fits σ K m n) : Cover (m.sub σ) n := Scoped.fill c

theorem AtLevel.subOf (c : AtLevel d₀ m n) (M : MapRule S) (h : M.rel d₀ d₁ σ) :
    AtLevel d₁ (m.sub σ) (n.sub σ) := by
  apply substOf M c _ h
  constructor
  · intro i; rw [sub_id]; exact .red .refl
  · intro i _; exact AtLevel.refl _ _

end FrontierResearch.DelayedTree
