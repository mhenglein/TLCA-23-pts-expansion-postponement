"""Emit a positive kernel proof for the paired-return seed.

Mirror the rules of FrontierResearch.Certify, sharing repeated judgments
and stopping at identical subterms during domain comparison. Python only
chooses a derivation. Every lookup, substitution, reduction and typing rule
is justified by a Lean proof term. No evaluation oracle enters the theorem.
"""

import re
from functools import cache

from syntax import lean_syntax


# A Good judgment may be reused in every valid extension by older names.
# Walk treats renaming by one as substitution by sh. Safe lets each closed
# subterm be skipped, including locally closed subterms under k binders.
_RULES = """
namespace SeedProof

def lifts : Nat → (Nat → Ty) → Nat → Ty
  | 0, σ => σ
  | n+1, σ => lift (lifts n σ)

def sh (i : Nat) : Ty := var (i+1)

def Walk (σ : Nat → Ty) (k : Nat) (a b : Ty) : Prop :=
  a.sub (lifts k σ) = b

variable {σ : Nat → Ty} {n k : Nat} {f g a b c d X Y T U : Ty}

theorem walkPair (op : Ty → Ty → Ty) (p : a = b) (q : c = d) : op a c = op b d :=
  congr (congrArg op p) q

theorem wapp (h : Walk σ k f g) (j : Walk σ k a b) :
    Walk σ k (app f a) (app g b) := walkPair app h j

theorem wpi (h : Walk σ k f g) (j : Walk σ (k+1) a b) :
    Walk σ k (pi f a) (pi g b) := walkPair pi h j

theorem wlam (h : Walk σ k f g) (j : Walk σ (k+1) a b) :
    Walk σ k (lam f a) (lam g b) := walkPair lam h j

theorem moved (h : Walk sh 0 a b) : a.ren Nat.succ = b :=
  (ren_as_sub a Nat.succ).trans h

theorem wsucc (p : Walk σ k (var n) a) (q : Walk sh 0 a b) :
    Walk σ (k+1) (var (n+1)) b :=
  (congrArg (ren Nat.succ) p).trans (moved q)

theorem liftsSucc (k : Nat) (σ : Nat → Ty) : lifts (k+1) σ = lifts k (lift σ) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg lift ih

def Safe (k : Nat) (t : Ty) := ∀ σ, Walk σ k t t

theorem raiseSafe (h : Safe k a) : Safe (k+1) a := by
  intro σ
  unfold Walk
  rw [liftsSucc]
  exact h (lift σ)

theorem step (d : Ty) (h : Walk (single a) 0 b c) : Red (app (lam d b) a) c :=
  (show b.inst a = c from h) ▸ Red.beta

def View (Γ : List Ty) (n : Nat) (T : Ty) := ∀ Δ, Lookup (Γ ++ Δ) n T

def Good (Γ : List Ty) (m T : Ty) :=
  ∀ Δ, Valid P .only (Γ ++ Δ) → R P (Γ ++ Δ) m T

variable {Γ : List Ty}

theorem here (Γ : List Ty) (w : Walk sh 0 a b) : View (a :: Γ) 0 b := by
  cases moved w
  exact fun _ => .zero

theorem there (d : Ty) (v : View Γ n a) (w : Walk sh 0 a b) :
    View (d :: Γ) (n+1) b := by
  cases moved w
  exact fun Δ => .succ (v Δ)

theorem readVar (v : View Γ n T) : Good Γ (var n) T :=
  fun Δ valid => valid.vars (v Δ)

theorem more (Ξ : List Ty) (h : Good Γ a T) : Good (Γ ++ Ξ) a T := by
  intro Δ
  rw [List.append_assoc]
  exact h (Ξ ++ Δ)

theorem ax : Good [] e e := fun _ valid => valid.sorts trivial

theorem piGood (p : Good Γ a e) (q : Good (a :: Γ) b e) : Good Γ (pi a b) e :=
  fun Δ v => .prod (p Δ v) (q Δ (v.extend (p Δ v))) trivial

theorem lamGood (p : Good Γ a e) (q : Good (a :: Γ) b T) (m : Good (a :: Γ) T e) :
    Good Γ (lam a b) (pi a T) :=
  fun Δ v => .abs (q Δ (v.extend (p Δ v))) (piGood p m Δ v)

theorem redGood (p : Good Γ a T) (r : Red T U) : Good Γ a U :=
  fun Δ v => .reduce rfl (p Δ v) r

theorem appExact (p : Good Γ f (pi d b)) (q : Good Γ a d) (s : Walk (single a) 0 b c) :
    Good Γ (app f a) c := by
  cases (show b.inst a = c from s)
  exact fun Δ v => .app (p Δ v) (q Δ v)

theorem appDomain (p : Good Γ f (pi d b)) (q : Good Γ a Y)
    (l : Red d Y) (s : Walk (single a) 0 b c) : Good Γ (app f a) c :=
  appExact (redGood p (.pi l .refl)) q s

theorem appGood (p : Good Γ f (pi d b)) (q : Good Γ a X)
    (l : Red d Y) (r : Red X Y) (s : Walk (single a) 0 b c) :
    Good Γ (app f a) c :=
  appDomain p (redGood q r) l s

theorem done (h : Good [] a e) : R P [] a e :=
  h [] ⟨fun h => .ax h, fun i => by cases i⟩
"""


def positive() -> str:
    """Generate inside FrontierResearch.Paired, following lean_syntax()."""
    lines = [_RULES]
    names = {}
    nodes = []

    @cache
    def add(tag, left=None, right=None):
        t = len(nodes)
        nodes.append((tag, left, right))
        if tag == "sort":
            names[t] = "e"
        elif tag == "var":
            names[t] = f"(var {left})"
        return t

    e = add("sort")
    env = {"e": e}

    # Import the literal DAG so the certificate uses the same constants.
    def parse(tokens):
        tok = next(tokens)
        if tok == "var":
            return add("var", int(next(tokens)))
        if tok in ("pi", "lam", "app"):
            return add(tok, parse(tokens), parse(tokens))
        return env[tok]

    for line in lean_syntax().splitlines():
        decl, expr = line.split(" := ")
        name = decl.split()[1]
        tokens = iter(re.findall(r"\w+", expr))
        t = parse(tokens)
        assert next(tokens, None) is None
        names.setdefault(t, name)
        env[name] = t

    def ref(t):
        if t not in names:
            tag, f, a = nodes[t]
            names[t] = f"t{t}"
            lines.append(f"def {names[t]} : Ty := {tag} {ref(f)} {ref(a)}")
        return names[t]

    @cache
    def ctx(c):
        if not c:
            return "[]"
        body = f"{ref(c[0])} :: {ctx(c[1:])}"
        key = f"c{len(lines)}"
        lines.append(f"def {key} : List Ty := {body}")
        return key

    # Retain every numbered statement, but derive each distinct judgment once.
    # In particular sub(t, x) and sub(t, x, 0) have different Python cache keys.
    proved = {}

    def prove(ty, proof):
        key = f"p{len(lines)}"
        lines.append(f"theorem {key} : {ty} := {proved.get(ty, proof)}")
        proved.setdefault(ty, key)
        return key

    @cache
    def extent(t):
        tag, f, a = nodes[t]
        if tag == "var":
            return f + 1
        if tag == "sort":
            return 0
        return max(extent(f), extent(a) - (tag != "app"))

    @cache
    def safe(t, k):
        tag, f, a = nodes[t]
        assert extent(t) <= k
        if tag in ("var", "sort"):
            proof = "fun _ => rfl"
        elif k > extent(t):
            proof = f"raiseSafe {safe(t, k-1)}"
        else:
            p, q = safe(f, k), safe(a, k + (tag != "app"))
            proof = f"fun σ => w{tag} ({p} σ) ({q} σ)"
        return prove(f"Safe {k} {ref(t)}", proof)

    @cache
    def sub(t, x, k=0):
        """Substitute x (or shift once for None), crossing k binders."""
        s = "sh" if x is None else f"(single {ref(x)})"
        if extent(t) <= k:
            # The parent Walk fixes the substitution, even under a binder.
            return t, f"({safe(t, k)} _)"
        tag, f, a = nodes[t]
        if tag == "var":
            if x is None or f > k:
                u = add("var", f + (1 if x is None else -1))
                proof = "rfl"
            elif k == 0:
                u, proof = x, "rfl"
            else:
                b, p = sub(add("var", f - 1), x, k - 1)
                u, q = sub(b, None)
                proof = f"wsucc {p} {q}"
        else:
            g, p = sub(f, x, k)
            b, q = sub(a, x, k + (tag != "app"))
            u = add(tag, g, b)
            proof = f"w{tag} {p} {q}"
        return u, prove(f"Walk {s} {k} {ref(t)} {ref(u)}", proof)

    def red(t, u, *steps):
        """Compose only the nonidentity steps, in reduction order."""
        if t == u:
            return ".refl"
        path = [p for p in steps if p != ".refl"]
        proof = path.pop()
        for p in reversed(path):
            proof = f"(.trans {p} {proof})"
        return prove(f"Red {ref(t)} {ref(u)}", proof)

    @cache
    def head(t):
        tag, f, a = nodes[t]
        if tag != "app":
            return t, ".refl"
        g, p = head(f)
        typ, d, b = nodes[g]
        w = add("app", g, a)
        r = red(t, w, f"Red.app {p} .refl")
        if typ != "lam":
            return w, r
        v, s = sub(b, a)
        u, q = head(v)
        return u, red(t, u, r, f"(step {ref(d)} {s})", q)

    @cache
    def join(t, x):
        """Find a common reduct, recursively comparing unequal fields."""
        if t == x:
            return t, ".refl", ".refl"
        a, l = head(t)
        b, r = head(x)
        if a == b:
            return a, l, r
        tag, f, u = nodes[a]
        tag2, g, v = nodes[b]
        assert tag == tag2 and tag in ("pi", "lam", "app")
        h, p, q = join(f, g)
        w, i, j = join(u, v)
        y = add(tag, h, w)
        left = red(t, y, l, f"(.{tag} {p} {i})")
        right = red(x, y, r, f"(.{tag} {q} {j})")
        return y, left, right

    @cache
    def lookup(c, n):
        if n == 0:
            u, s = sub(c[0], None)
            proof = f"here {ctx(c[1:])} {s}"
        else:
            t, p = lookup(c[1:], n-1)
            u, s = sub(t, None)
            proof = f"there {ref(c[0])} {p} {s}"
        return u, prove(f"View {ctx(c)} {n} {ref(u)}", proof)

    def check(c, t):
        # Keep the smallest prefix closed under declarations it needs.
        n = extent(t)
        j = 0
        while j < n:
            n = max(n, j + 1 + extent(c[j]))
            j += 1
        u, p = infer(c[:n], t)
        if n < len(c):
            p = f"(more {ctx(c[n:])} {p})"
        return u, p

    def expose(c, t):
        u, p = check(c, t)
        y, r = head(u)
        return y, p if y == u else f"(redGood {p} {r})"

    def sort(c, t):
        u, p = expose(c, t)
        assert u == e
        return p

    @cache
    def infer(c, t):
        tag, f, a = nodes[t]
        if tag == "sort":
            return e, "ax"
        if tag == "var":
            u, p = lookup(c, f)
            proof = f"readVar {p}"
        elif tag == "app":
            y, p = expose(c, f)
            form, d, b = nodes[y]
            assert form == "pi"
            x, q = check(c, a)
            common, l, r = join(d, x)
            u, s = sub(b, a)
            # Reduce exactly the sides that move to the common domain.
            if d == common:
                if x != common:
                    q = f"(redGood {q} {r})"
                proof = f"appExact {p} {q} {s}"
            elif x == common:
                proof = f"appDomain {p} {q} {l} {s}"
            else:
                proof = f"appGood {p} {q} {l} {r} {s}"
        else:
            p = sort(c, f)
            inner = (f,) + c
            if tag == "pi":
                u = e
                proof = f"piGood {p} {sort(inner, a)}"
            else:
                b, q = check(inner, a)
                u = add("pi", f, b)
                proof = f"lamGood {p} {q} {sort(inner, b)}"
        return u, prove(f"Good {ctx(c)} {ref(t)} {ref(u)}", proof)

    seed = sort((), env["seedClosed"])
    lines.append(f"theorem checked : R P [] seedClosed e := done {seed}")
    lines.append("end SeedProof")
    lines.append("theorem typedSeed : D P [] seedClosed e := Subject.sound SeedProof.checked")
    return "\n".join(lines) + "\n"
