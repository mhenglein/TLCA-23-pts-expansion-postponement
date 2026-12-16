"""Generate the targeted Lean stdin tests of #137, §§117–124.

Use one of historical, edge, hidden or normal. The default checks the
input and prints its SHA-256. --emit writes it to stdout for lean --stdin.
No compiler invocation, project build, cache changes or files are required
to regenerate the input. See the note for the separate import requirement.

The input is ordinary proof terms. The kernel must check each theorem.
Python shares subtrees, computes intermediate terms and proposes derivations.
It does not decide a negative judgment. The templates below express the
mathematical obligations for all the generated instances. The tests import
the existing rules and do not extend the project's Lean library.
"""

import argparse
from contextlib import redirect_stdout
from functools import cache
import hashlib
from io import StringIO
import sys

from hidden import data as hidden_data, normal_data, split_pi
from paired import (CT, HT, app, check, e, fixed, lift, loose, nfcheck, node,
                    nodes, normal, plug, spine, stages, steps, wh)

# Expected hashes are for traceability, not proof premises.
EXPECTED = {
    "historical": "1b0f95add4a08d514dcc5dada406ec055fcb1ca1a8311ac8cdaa6bfa8aeaaccb",
    "edge": "0e0953d8eb006125179f7cdc4ecf04d16ef6e8bd073ed48a99191f2d0fa1ad36",
    "hidden": "d86bcc80a20656a16bbc9f609c3768e41e5ca8ff8ed7a4559de6faf39e10133c",
    "normal": "9b38d4e368f1796aad8a71b870258d639bbedf1d6d780205b844e3fd8f107dbb",
}


class Syntax:
    """Give every term in the negative instance a short transparent name."""

    def __init__(self):
        self.names = {}

    def name(self, t):
        if t not in self.names:
            k, a, b = nodes[t]
            if k in ("pi", "lam", "app"):
                rhs = f"{k} {self.name(a)} {self.name(b)}"
            elif k == "var":
                rhs = "var " + str(a)
            else:
                assert k == "sort"
                rhs = "sort ()"
            self.names[t] = "k" + str(len(self.names))
            print("def", self.names[t], ": Tm Unit :=", rhs)
        return self.names[t]

    def mark(self, t, upper):
        """Supply the head and both persistent arguments of one frame."""
        op, a, b = nodes[t]
        assert op == "pi"
        op, idx, lam = nodes[b]
        assert op == "app" and idx == node("var", 0)
        op, s, body = nodes[lam]
        assert op == "lam" and s == e
        f, args = spine(body)
        assert len(args) == 6

        def witness(term):
            i, proof = trail(term)
            assert i-2 in (0, upper)
            eq = ".inr rfl" if i == 2 else ".inl rfl"
            return f"⟨{i},⟨{i-2},rfl,{eq}⟩,{proof}⟩"

        all_seven = ",".join(map(self.name, (f, *args)))
        paths = ",".join(map(witness, (f, args[3], args[5])))
        return (f"⟨{self.name(a)},(),{self.name(body)},rfl,{all_seven},"
                f"rfl,{paths}⟩")

    def scheme(self, t):
        fields = []
        for _ in range(6):
            a, t = split_pi(t)
            fields.append(self.name(a))
        return f"⟨{','.join(fields)},{self.name(t)},rfl,{self.mark(t, 2)}⟩"

    def exclude(self, title, c, h, m):
        target = self.name(node("pi", c, node("pi", h, m)))
        for tag, typ, proof in [
            ("C", "Scheme "+self.name(c), self.scheme(c)),
            ("H", "Scheme "+self.name(h), self.scheme(h)),
            ("m", "Semi either "+self.name(m), self.mark(m, 1)),
        ]:
            print(f"theorem {title}{tag} : {typ} := {proof}")
        print(f"theorem {title} {{P : Spec Unit}} {{Γ : List (Tm Unit)}} "
              f"{{x X : Tm Unit}} (r : Red {target} x) : ¬ R P Γ x X :=\n"
              f"  two {title}C {title}H {title}m r")
        print("#print axioms", title)
        return target


def trail(t):
    op, _, b = nodes[t]
    if op == "var":
        return nodes[t][1], ".plain"
    assert op == "lam"
    op, _, b = nodes[b]
    assert op == "lam"
    f, args = spine(b)
    assert len(args) == 2
    i, proof = trail(f)
    return i-2, "(.wrap "+proof+")"


def positives(mode):
    """Build a topologically ordered list of monomorphic Lean applications.

    A row names a constructor or proved theorem, then the row numbers of its
    inputs. The special row n carries a literal. The last two rows are the
    statement and proof. A wrong instruction must still pass kernel checking.
    """
    rows = []
    use_q = mode == "edge"
    infer = nfcheck if use_q else check

    @cache
    def row(op, *args):
        assert op == "n" or all(0 <= x < len(rows) for x in args)
        rows.append(" ".join(map(str, (op, *args))))
        return len(rows)-1

    def num(i):
        return row("n", i)

    @cache
    def tm(t):
        k, a, b = nodes[t]
        if k == "sort":
            return row("star")
        if k == "var":
            return row("vx", num(a))
        return row({"pi": "pa", "app": "ap", "lam": "la"}[k], tm(a), tm(b))

    @cache
    def env(ctx):
        if not ctx:
            return row("nilC")
        return row("pushC", tm(ctx[-1]), env(ctx[:-1]))

    @cache
    def lookup(ctx, i):
        if i == 0:
            return row("lz", env(ctx[:-1]), tm(ctx[-1]))
        return row("ls", env(ctx[:-1]), tm(ctx[-1]), tm(lift(ctx[-1-i], i)),
                   num(i-1), lookup(ctx[:-1], i-1))

    def terms(op, ts, *proofs):
        return row(op, *map(tm, ts), *proofs)

    def refl(t):
        return terms("rr", [t])

    def trans(a, b, c, h, j):
        if a == b:
            return j
        if b == c:
            return h
        return terms("rt", [a, b, c], h, j)

    def congr(k, a, b, c, d, h, j):
        return terms("r"+k[0], [a, b, c, d], h, j)

    def beta(t):
        _, f, a = nodes[t]
        op, s, b = nodes[f]
        assert op == "lam"
        return terms("rb", [s, b, a])

    @cache
    def weak(t):
        """Exhibit a reduction to the computed weak head."""
        if wh(t) == t:
            return refl(t)
        k, f, a = nodes[t]
        assert k == "app"
        g = wh(f)
        p = congr("app", f, a, g, a, weak(f), refl(a))
        if nodes[g][0] != "lam":
            return p
        v = app(g, a)
        w = plug(nodes[g][2], a)
        return trans(t, v, wh(t), p, trans(v, w, wh(t), beta(v), weak(w)))

    @cache
    def agree(u, v):
        """Exhibit domain conversion. The R application rule uses a join."""
        if u == v:
            return terms("cr", [u])
        i, j = wh(u), wh(v)
        if u != i or v != j:
            return terms("ct", [u, v, i, j], weak(u), agree(i, j), weak(v))
        k, a, b = nodes[u]
        h, c, d = nodes[v]
        assert k == h and k in ("pi", "lam", "app")
        return terms("c"+k[0], [a, b, c, d], agree(a, c), agree(b, d))

    @cache
    def normalize(t):
        u = normal(t)
        if u == t:
            return refl(t)
        v = wh(t)
        if v != t:
            return trans(t, v, u, weak(t), normalize(v))
        k, a, b = nodes[t]
        return congr(k, a, b, normal(a), normal(b), normalize(a), normalize(b))

    @cache
    def required(ctx, t):
        # §§118 and 123. These proofs accept an arbitrary older prefix.
        if not loose[t]:
            return 0
        op, a, b = nodes[t]
        if op == "var":
            return a+1
        if op == "app":
            return max(required(ctx, a), required(ctx, b))
        v = required(ctx+(a,), b)
        j = required(ctx, a if op == "pi" else infer(ctx, t))
        return max(j, v-1)

    @cache
    def derive(ctx, t):
        if use_q or mode == "normal":
            count = len(ctx)-required(ctx, t)
            if count > 0:
                return row("thick", env(ctx[count:]), env(ctx[:count]),
                           tm(t), tm(infer(ctx, t)), derive(ctx[count:], t))
        z = env(ctx)
        op, a, b = nodes[t]
        if t == e:
            return row("vs", z)
        if mode in ("hidden", "historical") and not loose[t] and ctx:
            return row("ve", z, tm(t), tm(infer(ctx, t)), derive((), t))
        if op == "var":
            return row("vv", z, num(a), tm(infer(ctx, t)), lookup(ctx, a))
        if op == "app":
            x, y = infer(ctx, a), infer(ctx, b)
            u, v = split_pi(wh(x))
            if use_q:
                assert x == wh(x) and u == y and nodes[a][0] in ("var", "app")
                return row("va", z, *map(tm, [a, b, u, v, infer(ctx, t)]),
                           derive(ctx, a), derive(ctx, b),
                           normalize(plug(v, b)), row("hh"))
            return row("va", z, *map(tm, [a, b, x, y, u, v]),
                       derive(ctx, a), weak(x), derive(ctx, b), agree(u, y))
        y = infer(ctx+(a,), b)
        if op == "pi":
            x = infer(ctx, a)
            if use_q:
                assert x == y == e
                return row("vp", z, tm(a), tm(b), derive(ctx, a), derive(ctx+(a,), b))
            return row("vp", z, *map(tm, [a, b, x, y]),
                       derive(ctx, a), weak(x), derive(ctx+(a,), b), weak(y))
        assert op == "lam"
        return row("vl", z, tm(a), tm(b), tm(y),
                   derive(ctx, infer(ctx, t)), derive(ctx+(a,), b))

    @cache
    def prove_nf(t):
        op, a, b = nodes[t]
        if op == "var":
            return row("nv", num(a))
        if op == "sort":
            return row("ns")
        if op == "app":
            assert nodes[a][0] in ("var", "app")
            return terms("na", [a, b], prove_nf(a), prove_nf(b), row("nh"))
        assert op in ("pi", "lam")
        return terms("n"+op[0], [a, b], prove_nf(a), prove_nf(b))

    def close(c, h, a, b):
        t = node("pi", h, a)
        v = node("pi", h, b)
        p = node("pi", c, t)
        q = node("pi", c, v)
        assert wh(a) == b
        r = congr("pi", c, t, c, v, refl(c),
                  congr("pi", h, a, h, b, refl(h), weak(a)))
        return p, q, r

    if mode == "historical":
        data = stages(0)
        m, v, r = close(CT, HT, data[0][0], data[1][2])
        assert check((), m) == e
        h = derive((), m)
        name = "ok117"
    elif mode == "edge":
        g, _, start = fixed()
        y = steps(start, 4)
        ct, tail = split_pi(y)
        ht, t = split_pi(tail)
        assert wh(start) == y
        first = weak(start)
        p, v, rest = close(ct, ht, t, steps(t, 6))
        assert p == y
        r = trans(start, y, v, first, rest)
        h = derive((), g)
        m, name = g, "ok118"
    elif mode == "normal":
        c, h0, a, b, m, v = normal_data()
        assert check((), m) == e
        h, r = derive((), m), prove_nf(v)
        name = "ok123"
    else:
        a, j = hidden_data()
        m = node("pi", CT, node("pi", a, j))
        v = HT
        assert check((), m) == check((), v) == e
        h, r = derive((), m), derive((), v)
        name = "ok120"
    subjects = [c, h0, a, b] if mode == "normal" else [m, v]
    for t in subjects:
        tm(t)
    terms("target", [v] if mode == "historical" else subjects)
    terms("certify", subjects, h, r)
    print("\n".join(rows))
    print('")               `'+name)
    print("#print axioms", name)


def last_field(syntax, c, a, h, j, after, text):
    """Pass the actual last-field terms explicitly to Shorten.last."""
    x, y = a, after
    for _ in range(5):
        ca, x = split_pi(x)
        cy, y = split_pi(y)
        assert ca == cy
    w, body = split_pi(y)
    args = (c, a, h, j, w, body, x, y)
    for label, key in zip("CAHJWBXY", args, strict=True):
        text = text.replace("@"+label+"@", syntax.names[key])
    print(text)


def emit_normal():
    """Place untrusted terms on both sides of the same normalFall theorem."""
    print("import FrontierResearch.ExtraArgument.Fixed.Normal")
    print("import FrontierResearch.Thin")
    print(OBSTRUCTION)
    print("end FrontierResearch.Paired115")
    print(NORMAL_RULES + NORMAL_OPEN + COMMON_ARM + INNER_EQ + NORMAL_LOSS)
    print("namespace FrontierResearch.Paired115")
    print("open Tm")
    c, h, a, b, _, _ = normal_data()
    syntax = Syntax()
    ct, ht, _, bt = map(syntax.name, (c, h, a, b))
    print("end FrontierResearch.Paired115")
    print("open FrontierResearch FrontierResearch.Paired115 FrontierResearch.Hidden120")
    print(f"theorem cs123 : Scheme {ct} := {syntax.scheme(c)}")
    print(f"theorem hs123 : Scheme {ht} := {syntax.scheme(h)}")
    dom, pair = split_pi(b)
    k, f, lam = nodes[pair]
    assert k == "app" and nodes[lam][:2] == ("lam", e)
    v, xs = spine(nodes[lam][2])
    assert v == node("var", 2) and len(xs) == 6
    u, first = trail(xs[3])
    w, second = trail(xs[5])
    assert (u, w) == (3, 4)
    terms = ",".join(map(syntax.name, (dom, f, *xs)))
    print(f"theorem bs123 : singleField {bt} := ⟨{terms},rfl,{first},{second}⟩")
    print(READ_ROWS)
    positives("normal")
    last_field(syntax, c, a, h, b, c, NORMAL_LAST)


def emit(mode):
    print("import Lean")
    if mode == "normal":
        return emit_normal()
    if mode == "edge":
        print("import FrontierResearch.Pivotal")
    print(OBSTRUCTION)
    syntax = Syntax()
    if mode == "edge":
        _, _, start = fixed()
        c, y = split_pi(steps(start, 4))
        h, t = split_pi(y)
        target = syntax.exclude("closedTen", c, h, steps(t, 6))
    else:
        target = syntax.exclude("rawOne", CT, HT, stages(0)[1][2])
        if mode == "hidden":
            a, j = hidden_data()
            syntax.name(a)
    print("end FrontierResearch.Paired115")
    print(POSITIVE[mode]+READ_ROWS)
    positives(mode)
    if mode == "historical":
        print(HISTORICAL.replace("TARG117", target))
    elif mode == "edge":
        print(EDGE.replace("TARG118", target))
    else:
        print(HIDDEN)
        last_field(syntax, CT, a, HT, j, HT, LAST_STEP)


def main():
    if not __debug__:
        raise RuntimeError("run without -O")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=EXPECTED)
    parser.add_argument("--emit", action="store_true",
                        help="write the checked bytes to stdout instead of the digest")
    args = parser.parse_args()
    output = StringIO()
    with redirect_stdout(output):
        emit(args.mode)
    data = output.getvalue().encode("utf-8")
    digest = hashlib.sha256(data).hexdigest()
    if digest != EXPECTED[args.mode]:
        raise ValueError(f"unexpected generated input for {args.mode} ({digest})")
    if args.emit:
        sys.stdout.buffer.write(data)
    else:
        print(f"{args.mode} {len(data)} bytes {digest}")


# Proof templates for generation on stdin only. See the linked proof steps
# in the note. No proof declaration can be taken from an unchecked row.

# §§115 and 117. Follow the distinguished variable under raw substitution.
# Keep its returned inputs through reduction, then use the 3-position test.

OBSTRUCTION = r'''import FrontierResearch.Spines
import FrontierResearch.Pair
namespace FrontierResearch.Paired115
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ Δ Ξ : List (Tm S)} {i j : Nat}
  {A B X Y T U Z m m' a b f t : Tm S} {s e : S} {ρ : Nat → Nat}
  {σ : Nat → Tm S} {l r q : List (Tm S)}

-- A relaxation without structural rules. Keep both formation premises.
inductive L : List (Tm S) → Tm S → Tm S → Prop
  | ax {Γ : List (Tm S)} {s t : S} : L Γ (sort s) (sort t)
  | var {Γ : List (Tm S)} {i : Nat} {X : Tm S} : Lookup Γ i X → L Γ (var i) X
  | pi {Γ : List (Tm S)} {A B : Tm S} {s t u : S} : L Γ A (sort s) → L (A::Γ) B (sort t) → L Γ (pi A B) (sort u)
  | lam {Γ : List (Tm S)} {A b B : Tm S} {s : S} : L (A::Γ) b B → L Γ (pi A B) (sort s) → L Γ (lam A b) (pi A B)
  | app {Γ : List (Tm S)} {f a A B : Tm S} : L Γ f (pi A B) → L Γ a A → L Γ (app f a) (B.inst a)
  | red {Γ : List (Tm S)} {m U T : Tm S} : L Γ m U → Red U T → L Γ m T

def Map (Γ Δ : List (Tm S)) (ρ : Nat → Nat) :=
  ∀ {i T}, Lookup Γ i T → Lookup Δ (ρ i) (T.ren ρ)

theorem Map.up (g : Map Γ Δ ρ) : Map (A::Γ) (A.ren ρ::Δ) (under ρ) := by
  have h (t : Tm S) : (t.ren Nat.succ).ren (under ρ) = (t.ren ρ).ren Nat.succ := by
    rw [ren_ren, ren_ren]; rfl
  intro i t d
  cases d with
  | zero => rw [h]; exact .zero
  | succ u => rw [h]; exact .succ (g u)

theorem L.rename (k : L Γ m U) (s : Map Γ Δ ρ) : L Δ (m.ren ρ) (U.ren ρ) := by
  induction k generalizing ρ Δ with
  | ax => exact .ax
  | var d => exact .var (s d)
  | pi _ _ h j => exact .pi (h s) (j s.up)
  | lam _ _ h j => exact .lam (h s.up) (j s)
  | app _ _ h j => rw [ren_inst]; exact .app (h s) (j s)
  | red _ r h => exact .red (h s) (r.ren _)

theorem relax (k : R P Γ m U) : L Γ m U := by
  induction k with
  | ax => exact .ax
  | start => exact .var .zero
  | wk _ _ h _ => exact h.rename (fun d => .succ d)
  | prod _ _ _ h j => exact .pi h j
  | abs _ _ h j => exact .lam h j
  | app _ _ h j => exact .app h j
  | reduce _ _ r h => exact .red h r
  | conv g => cases g

theorem lu (d : Lookup Γ i X) (f : Lookup Γ i Y) : X = Y := by
  induction d generalizing Y with
  | zero => cases f; rfl
  | succ _ ih => cases f with | succ k => rw [ih k]

inductive EndAt : Nat → Tm S → Prop
 | var {i : Nat} : EndAt i (var i)
 | app {i : Nat} {m a : Tm S} : EndAt i m → EndAt i (app m a)
 | lam {i : Nat} {A m : Tm S} : EndAt (i+1) m → EndAt i (lam A m)

inductive Run (v : Nat) : Tm S → List (Tm S) → List (Tm S) → Prop
 | done {l : List (Tm S)} : Run v (var v) l l
 | push {f a : Tm S} {l r : List (Tm S)} : Run v f (a::l) r → Run v (app f a) l r
 | pop {A b a : Tm S} {l r : List (Tm S)} : Run v (b.inst a) l r → Run v (lam A b) (a::l) r

inductive Get : Tm S → List (Tm S) → Tm S → Prop
 | nil {X Y : Tm S} : Red X Y → Get X [] Y
 | cons {X A B a T : Tm S} {l : List (Tm S)} : Red X (pi A B) → Get (B.inst a) l T → Get X (a::l) T

theorem Get.back (d : Red X Y) (g : Get Y l T) : Get X l T := by
  cases g with
  | nil q => exact .nil (d.trans q)
  | cons q r => exact .cons (d.trans q) r

theorem Get.first (h : Get (pi A B) (a::l) T) : Get (B.inst a) l T := by
  cases h with
  | cons r u =>
    obtain ⟨_, _, eq, _, p⟩ := r.pi_inv
    cases eq
    exact Get.back (p.sub (single a)) u

def add (σ : Nat → Tm S) (u : Tm S) (i : Nat) :=
  (lift σ i).inst u

theorem add_succ (σ : Nat → Tm S) (u : Tm S) (i) : add σ u (i+1) = σ i :=
  inst_ren_succ _ _

theorem up_add (σ : Nat → Tm S) (u t : Tm S) : (t.ren Nat.succ).sub (add σ u) = t.sub σ := by
  rw [sub_ren]
  simp only [Nat.succ_eq_add_one, add_succ]

theorem subadd (σ : Nat → Tm S) (u t : Tm S) :
    (t.sub (lift σ)).inst u = t.sub (add σ u) := by
  rw [inst, sub_sub]; rfl


theorem path (k : L Γ m T) (h : EndAt i m) (d : Lookup Γ i X)
    (f : σ i = var j) (p : Run j (m.sub σ) l r)
    (o : Get (T.sub σ) l U) : Get (X.sub σ) r U := by
  induction k generalizing i X σ l with
  | ax => cases h
  | pi => cases h
  | var g =>
    cases h
    rw [lu d g]
    simp only [Tm.sub, f] at p
    cases p
    exact o
  | red _ q ih => exact ih h d f p (Get.back (q.sub σ) o)
  | app _ _ ih _ =>
    cases h with | app w =>
      rw [sub_inst] at o
      simp only [Tm.sub] at p
      cases p with
      | push p1 => exact ih w d f p1 (.cons .refl o)
  | lam _ _ ih _ =>
    cases h with | lam w =>
      simp only [Tm.sub] at p o
      cases p with
      | @pop _ _ v _ _ p1 =>
        have q := o.first
        rw [subadd] at p1 q
        have a := ih w (.succ d) ((add_succ σ v i).trans f) p1 q
        rwa [up_add] at a

theorem pathR (k : R P Γ m T) (h : EndAt i m) (d : Lookup Γ i X)
    (p : Run i m [] r) : Get X r T := by
  have v := path (relax k) h d (σ := var) (j := i) (U := T) (l := []) (r := r) rfl
  simp only [sub_id] at v
  exact v p (.nil .refl)




variable {ν : Nat → Tm S}
theorem EndAt.sub (h : EndAt i m) (f : σ i = Tm.var j) : EndAt j (m.sub σ) := by
  induction h generalizing j σ with
  | var => simp only [Tm.sub, f]; exact .var
  | app _ ih => exact .app (ih f)
  | lam _ ih =>
    apply EndAt.lam
    exact ih (show lift σ (_+1) = Tm.var (j+1) from congrArg (Tm.ren Nat.succ) f)

theorem EndAt.par (h : EndAt i m) (d : Par m m') : EndAt i m' := by
  induction d generalizing i with
  | var => exact h
  | sort | pi => cases h
  | app _ _ ih _ => cases h with | app g => exact .app (ih g)
  | lam _ _ _ ih => cases h with | lam g => exact .lam (ih g)
  | beta _ _ ih _ =>
    cases h with | app g =>
      cases g with | lam k => exact (ih k).sub (σ := single _) rfl

inductive Ps : List (Tm S) → List (Tm S) → Prop
 | nil : Ps [] []
 | cons {x y : Tm S} {xs ys : List (Tm S)} : Par x y → Ps xs ys → Ps (x::xs) (y::ys)

theorem Ps.weaken (p : Ps l r) (g : Get X r T) : Get X l T := by
  induction p generalizing X with
  | nil => exact g
  | cons a _ ih =>
    cases g with
    | cons d q => exact .cons d (Get.back (Root.arg _ a.red) (ih q))

theorem addPair {x y : Tm S} (s : ∀ i, Par (σ i) (ν i)) (a : Par x y) :
    ∀ j, Par (add σ x j) (add ν y j) := by
  intro j
  cases j with
  | zero => exact a
  | succ n => rw [add_succ, add_succ]; exact s n

theorem runs (d : Par m m') (h : EndAt i m)
    (s : ∀ n, Par (σ n) (ν n))
    (a : σ i = Tm.var j) (b : ν i = Tm.var j)
    (p : Run j (m.sub σ) l r) (g : Ps l q) :
    ∃ r', Run j (m'.sub ν) q r' ∧ Ps r r' := by
  induction d generalizing i σ ν l r q with
  | var =>
    cases h
    simp only [Tm.sub, a] at p
    cases p
    simp only [Tm.sub, b]
    exact ⟨_, .done, g⟩
  | sort | pi => cases h
  | app _ pa ih _ =>
    cases h with | app w =>
      simp only [Tm.sub] at p
      cases p with
      | push f =>
        obtain ⟨_,k,u⟩ := ih w s a b f (.cons (pa.sub s) g)
        exact ⟨_, .push k, u⟩
  | lam _ _ _ ih =>
    cases h with | lam w =>
      simp only [Tm.sub] at p
      cases p with
      | pop f =>
        cases g with
        | cons z ss =>
          rw [subadd] at f
          obtain ⟨_,k,u⟩ := ih w (addPair s z)
              ((add_succ _ _ _).trans a) ((add_succ _ _ _).trans b) f ss
          rw [← subadd] at k
          exact ⟨_, .pop k, u⟩
  | beta _ pa ih _ =>
    cases h with | app w =>
      cases w with | lam z =>
        simp only [Tm.sub] at p
        cases p with | push f =>
          cases f with | pop k =>
            rw [subadd] at k
            rw [sub_inst, subadd]
            exact ih z (addPair s (pa.sub s)) ((add_succ _ _ _).trans a)
              ((add_succ _ _ _).trans b) k g

theorem track (h : EndAt i m) (d : Red m m') (p : Run i m [] r) :
    EndAt i m' ∧ ∃ r', Run i m' [] r' ∧ ∀ X T, Get X r' T → Get X r T := by
  refine d.preserve (Q := fun v => EndAt i v ∧
      ∃ r', Run i v [] r' ∧ ∀ X T, Get X r' T → Get X r T) ?_ ⟨h,r,p,fun _ _ k => k⟩
  rintro _ _ ⟨k,rs,v,g⟩ s
  have w := runs s k (σ := var) (ν := var) (fun _ => .var)
    (j := i) rfl rfl (l := []) (q := []) (r := rs) (by rw [sub_id]; exact v) .nil
  rw [sub_id] at w
  obtain ⟨_,j,h⟩ := w
  exact ⟨k.par s, _,j,fun X T d => g X T (h.weaken d)⟩

theorem allR (h : EndAt i m) (d : Lookup Γ i X) (p : Run i m [] r)
    (q : Red m m') (k : R P Γ m' T) : Get X r T := by
  obtain ⟨o,_,g,f⟩ := track h q p
  exact f _ _ (pathR k o d g)




abbrev Fam (S : Type u) := List (Tm S) → Tm S → Prop
variable {F : Fam S}

def Cone (F : Fam S) (Γ : List (Tm S)) (t : Tm S) :=
  ∃ v, F Γ v ∧ Red v t

def Outer (A : Tm S) (s : S) (b : Tm S) :=
  pi A (app (var 0) (lam (sort s) b))

def Continues (F : Fam S) : Prop :=
  ∀ {Γ m}, F Γ m → ∃ A s b, m = Outer A s b ∧
    ∀ A', Red A A' → ∃ i X l, EndAt i b ∧ Run i b [] l ∧
      Lookup (sort s :: A' :: Γ) i X ∧
      ∀ T, Get X l T → Cone F (sort s :: A' :: Γ) T

theorem appvar (r : Red (app (var i) a) b) :
    ∃ c, b = app (var i) c ∧ Red a c := by
  obtain ⟨g, c, h, v, k⟩ := Root.fromApp r
  have no : ∀ {x y : Tm S}, Red x y → x = var i → y = var i := by
    intro x y p e
    induction p with
    | refl => exact e
    | trans _ _ ih jh => exact jh (ih e)
    | _ => cases e
  obtain rfl := no h rfl
  rcases k with e|⟨_,_,u,_⟩
  · exact ⟨c,e,v⟩
  · cases u

theorem moveOn (d : Continues F) (z : Cone F Γ t) :
    ∃ A s b, t = Outer A s b ∧ ∀ T, L (sort s::A::Γ) b T → Cone F (sort s::A::Γ) T := by
  obtain ⟨m,h,r⟩ := z
  obtain ⟨A,s,b,rfl,k⟩ := d h
  obtain ⟨A',_,rfl,g,v⟩ := r.pi_inv
  obtain ⟨_,rfl,p⟩ := appvar v
  obtain ⟨_,b',rfl,da,db⟩ := Root.fromLam p
  rw [da.fromSort]
  refine ⟨A',s,b',rfl,?_⟩
  intro T u
  obtain ⟨_,_,l,w,f,c,a⟩ := k A' g
  obtain ⟨o,rs,q,j⟩ := track w db f
  apply a
  apply j
  have d' := path u o c (σ := var) (j := _) (U := T) (l := []) (r := rs) rfl
  simp only [sub_id] at d'
  exact d' q (.nil .refl)

def Visit (F : Fam S) (Γ : List (Tm S)) (A b : Tm S) :=
  ∃ W, L (A::Γ) b W ∧ ¬ Cone F (A::Γ) W

structure Avoid (F : Fam S) (Γ : List (Tm S)) (t : Tm S) : Prop where
  no : ¬ Cone F Γ t
  second : ∀ {A b}, t = pi A b → ¬ Cone F (A::Γ) b
  abs : ∀ {A b}, t = lam A b → Visit F Γ A b
  arg : ∀ {f A b}, t = app f (lam A b) → Visit F Γ A b

theorem noOther (d : Continues F) (o : ∀ A b, m ≠ pi A b) : ¬ Cone F Γ m := by
  intro v
  obtain ⟨_,_,_,e,_⟩ := moveOn d v
  exact o _ _ e

theorem evades (d : Continues F) (k : L Γ m T) : Avoid F Γ m := by
  induction k with
  | ax | var =>
    exact ⟨noOther d (by intros _ _ p; cases p), (by intros _ _ p; cases p),
      (by intros _ _ p; cases p), by intros _ _ _ p; cases p⟩
  | red _ _ h => exact h
  | pi _ _ _ j =>
    refine ⟨?_, ?_, (by intros _ _ p; cases p), by intros _ _ _ p; cases p⟩
    · intro v
      obtain ⟨A,s,b,eq,z⟩ := moveOn d v
      unfold Outer at eq
      cases eq
      obtain ⟨_,g,h⟩ := j.arg rfl
      exact h (z _ g)
    · intro _ _ p
      cases p
      exact j.no
  | app _ _ _ j =>
    refine ⟨noOther d (by intros _ _ p; cases p), (by intros _ _ p; cases p),
      (by intros _ _ p; cases p), ?_⟩
    intro _ _ _ p
    cases p
    exact j.abs rfl
  | lam u _ _ j =>
    refine ⟨noOther d (by intros _ _ p; cases p), (by intros _ _ p; cases p),
      ?_, by intros _ _ _ p; cases p⟩
    intro _ _ p
    cases p
    exact ⟨_,u, j.second rfl⟩

theorem impossible (d : Continues F) (h : F Γ m) (q : Red m t) (k : R P Γ t T) : False :=
  (evades d (relax k)).no ⟨_,h,q⟩

theorem blocks (d : Continues F) (h : F Γ m) (q : Red m t)
    (k : D P Γ t (sort s)) : ¬ EP P := by
  intro ep
  obtain ⟨_,_,u⟩ := Repair.drop (ep _ _ _ k)
  exact impossible d h q u





-- Both orders use the same two slots. No typing requirements on the domains.
inductive Trail : Nat → Tm S → Prop
 | plain {i : Nat} : Trail i (var i)
 | wrap {i : Nat} {A B t u v : Tm S} : Trail (i+2) t →
     Trail i (lam A (lam B (app (app t u) v)))

theorem Trail.ends (p : Trail i m) : EndAt i m := by
  induction p with
  | plain => exact .var
  | wrap _ ih => exact .lam (.lam (.app (.app ih)))

theorem Trail.ren (p : Trail i m) (ρ) : Trail (ρ i) (m.ren ρ) := by
  induction p generalizing ρ with
  | plain => exact .plain
  | wrap _ ih => exact .wrap (ih (under (under ρ)))

theorem Trail.pass (p : Trail i m) (z : Trail j (σ i)) : Trail j (m.sub σ) := by
  induction p generalizing j σ with
  | plain => exact z
  | wrap _ ih =>
    apply Trail.wrap
    apply ih
    exact (z.ren Nat.succ).ren Nat.succ

theorem Trail.doTwo (p : Trail i m) (z : σ i = var j) (x y : Tm S) (xs) :
    ∃ a b, Run j (m.sub σ) (x::y::xs) (a::b::xs) := by
  induction p generalizing σ x y with
  | plain =>
    simp only [Tm.sub,z]
    exact ⟨_,_,.done⟩
  | @wrap i A B t u v _ ih =>
    let ν := add (add σ x) y
    have h : ν (i+2) = var j := by
      unfold ν
      rw [add_succ, add_succ, z]
    obtain ⟨a,b,r⟩ := ih h (u.sub ν) (v.sub ν)
    refine ⟨a,b,?_⟩
    change Run _ (lam _ ((lam B (app (app t u) v)).sub (lift σ))) _ _
    apply Run.pop
    rw [subadd]
    change Run _ (lam _ ((app (app t u) v).sub (lift (add σ x)))) _ _
    apply Run.pop
    rw [subadd]
    exact .push (.push r)

def slot (v : Nat → Prop) (t : Tm S) := ∃ i, v i ∧ Trail i t

def sixA (f a b c d x y : Tm S) :=
  app (app (app (app (app (app f a) b) c) d) x) y

def Ready (v : Nat → Prop) (m : Tm S) := ∃ f a b c d x y,
  m = sixA f a b c d x y ∧ slot v f ∧ slot v d ∧ slot v y

def Semi (v : Nat → Prop) (m : Tm S) :=
  ∃ A e b, m = Outer A e b ∧ Ready (fun i => ∃ j, i=j+2 ∧ v j) b

def picks (i : Nat) := i = 2 ∨ i = 0
def sixP (A B C D E F b : Tm S) :=
  pi A (pi B (pi C (pi D (pi E (pi F b)))))

def Scheme (t : Tm S) :=
  ∃ A B C D E F b, t = sixP A B C D E F b ∧ Semi picks b

def ok (Γ : List (Tm S)) (i : Nat) :=
  ∃ X Y, Lookup Γ i X ∧ Scheme Y ∧ Red Y X

def hit (Γ : List (Tm S)) (m : Tm S) := Semi (ok Γ) m

variable {I J : Nat → Prop}

theorem Ready.pass (u : Ready I m) (s : ∀ i, I i → slot J (σ i)) :
    Ready J (m.sub σ) := by
  have k : ∀ t, slot I t → slot J (t.sub σ) := by
    rintro t ⟨i,p,r⟩
    obtain ⟨j,h,t⟩ := s i p
    exact ⟨j,h,r.pass t⟩
  obtain ⟨f,a,b,c,d,x,y,rfl,g,h,l⟩ := u
  exact ⟨_,_,_,_,_,_,_,rfl,k _ g,k _ h,k _ l⟩

theorem Semi.pass (u : Semi I m) (s : ∀ i, I i → slot J (σ i)) :
    Semi J (m.sub σ) := by
  obtain ⟨A,e,b,rfl,r⟩ := u
  refine ⟨_,_,_,rfl, Ready.pass r ?_⟩
  rintro _ ⟨i,rfl,p⟩
  obtain ⟨j,q,h⟩ := s i p
  exact ⟨j+2, ⟨j,rfl,q⟩,(h.ren Nat.succ).ren Nat.succ⟩

theorem Scheme.ren (d : Scheme T) (ρ) : Scheme (T.ren ρ) := by
  obtain ⟨A,B,C,D,E,F,b,rfl,r⟩ := d
  refine ⟨_,_,_,_,_,_,_, rfl, ?_⟩
  change Semi picks (b.ren (under (under (under (under (under (under ρ)))))))
  rw [ren_as_sub]
  apply r.pass
  rintro i (rfl|rfl)
  · exact ⟨2, .inl rfl,.plain⟩
  · exact ⟨0, .inr rfl,.plain⟩

theorem ok.wk (v : ok Γ i) (a) : ok (a::Γ) (i+1) := by
  obtain ⟨X,Y,h,q,r⟩ := v
  exact ⟨_,_,.succ h,q.ren Nat.succ,r.ren Nat.succ⟩


theorem passSix {a b c d x y : Tm S} (p : Scheme X)
    (h : slot (ok Γ) d) (j : slot (ok Γ) y)
    (r : Get X [a,b,c,d,x,y] T) : Cone hit Γ T := by
  obtain ⟨A,B,C,D,E,F,t,rfl,s⟩ := p
  unfold sixP at r
  have u := r.first
  simp only [inst, Tm.sub] at u
  have w := u.first
  simp only [inst, Tm.sub] at w
  have k := w.first
  simp only [inst, Tm.sub] at k
  have v := k.first
  simp only [inst, Tm.sub] at v
  have z := v.first
  simp only [inst, Tm.sub] at z
  have m := z.first
  cases m with
  | nil r =>
    unfold inst at r
    rw [sub_sub t,sub_sub t, sub_sub t, sub_sub t, sub_sub t] at r
    refine ⟨_,s.pass ?_,r⟩
    rintro i (rfl|rfl)
    · change slot (ok Γ) ((((d.ren Nat.succ).ren Nat.succ).sub (lift (single x))).inst y)
      rw [sub_ren_succ, inst_ren_succ, ← inst, inst_ren_succ]
      exact h
    · exact j

theorem works : Continues (hit (S := S)) := by
  rintro Γ m ⟨A,s,b,rfl,f,a,g,c,d,x,y,rfl,k,u,v⟩
  refine ⟨A,s,_,rfl,?_⟩
  intro A' _
  let Δ := (sort s::A'::Γ)
  have advance {t : Tm S} (p : slot (S := S) (fun i => ∃ j,i=j+2 ∧ ok Γ j) t) :
      slot (S := S) (ok Δ) t := by
    obtain ⟨_,⟨j,rfl,z⟩,w⟩ := p
    exact ⟨_,(z.wk A').wk _,w⟩
  obtain ⟨i,⟨X,Y,o,p,q⟩,z⟩ := advance k
  obtain ⟨a',b',r⟩ := z.doTwo (σ := Tm.var) (j := i) rfl a g [c,d,x,y]
  rw [sub_id] at r
  refine ⟨i,X,_,?_, .push (.push (.push (.push (.push (.push r))))),o,?_⟩
  · exact .app (.app (.app (.app (.app (.app z.ends)))))
  · intro T j
    exact passSix p (advance u) (advance v) (j.back q)

theorem never (h : hit Γ m) (q : Red m t) : ¬ R P Γ t T :=
  impossible works h q

theorem test (h : hit Γ m) (k : D P Γ m (sort s)) : ¬ EP P :=
  blocks works h .refl k






def either (i : Nat) := i = 1 ∨ i = 0

theorem two {C H : Tm S} (c : Scheme C) (h : Scheme H) (p : Semi either m)
    (q : Red (pi C (pi H m)) t) (k : R P Γ t T) : False := by
  obtain ⟨c',_,rfl,d,qq⟩ := q.pi_inv
  obtain ⟨h',n,rfl,f,g⟩ := qq.pi_inv
  have lcod : ∀ {A b Y : Tm S} {Ξ}, L Ξ (pi A b) Y → ∃ s, L (A::Ξ) b (sort s) := by
    intro a b y ξ l
    generalize e : pi a b = v at l
    induction l generalizing a b with
    | pi _ l _ _ => cases e; exact ⟨_,l⟩
    | red _ _ ih => exact ih e
    | _ => cases e
  obtain ⟨_,j⟩ := lcod (relax k)
  obtain ⟨_,j⟩ := lcod j
  have r : hit (h'::c'::Γ) m := by
    have u : Semi (ok (h'::c'::Γ)) (m.sub var) := by
      apply p.pass
      rintro i (rfl|rfl)
      · have a : ok (c'::Γ) 0 := ⟨_,_,.zero,c.ren Nat.succ,d.ren _⟩
        exact ⟨_,a.wk h',.plain⟩
      · exact ⟨_,⟨_,_,.zero,h.ren Nat.succ,f.ren _⟩,.plain⟩
    rwa [sub_id] at u
  exact (evades works j).no ⟨_,r,g⟩


'''

# Positive instructions for the ordinary R certificates and the Q certificate.

CONVERSIONS = r'''theorem rr (x : E) : Red x x := .refl
theorem rt (a b c : E) (p : Red a b) (q : Red b c) : Red a c := .trans p q
theorem ra (a b c d : E) (p : Red a c) (q : Red b d) : Red (app a b) (app c d) := .app p q
theorem rl (a b c d : E) (p : Red a c) (q : Red b d) : Red (lam a b) (lam c d) := .lam p q
theorem rp (a b c d : E) (p : Red a c) (q : Red b d) : Red (pi a b) (pi c d) := .pi p q
theorem rb (a b c : E) : Red (app (lam a b) c) (b.inst c) := .beta
theorem cr (x : E) : Conv x x := .red .refl
theorem ct (a b c d : E) (p : Red a c) (q : Conv c d) (r : Red b d) : Conv a b :=
  .trans (.red p) (.trans q (.symm (.red r)))
theorem ca (a b c d : E) (p : Conv a c) (q : Conv b d) : Conv (app a b) (app c d) := by
  obtain ⟨_,p,r⟩ := p.join
  obtain ⟨_,q,s⟩ := q.join
  exact .trans (.red (.app p q)) (.symm (.red (.app r s)))
theorem cl (a b c d : E) (p : Conv a c) (q : Conv b d) : Conv (lam a b) (lam c d) := by
  obtain ⟨_,p,r⟩ := p.join
  obtain ⟨_,q,s⟩ := q.join
  exact .trans (.red (.lam p q)) (.symm (.red (.lam r s)))
theorem cp (a b c d : E) (p : Conv a c) (q : Conv b d) : Conv (pi a b) (pi c d) := by
  obtain ⟨_,p,r⟩ := p.join
  obtain ⟨_,q,s⟩ := q.join
  exact .trans (.red (.pi p q)) (.symm (.red (.pi r s)))
'''


R_RULES = r'''namespace FrontierResearch.Check117
open Tm Regular
abbrev E := Tm Unit
abbrev Env := List E
def sys : Spec Unit := ⟨fun _ _ => True, fun _ _ _ => True⟩
def star : E := sort ()
def V (g : Env) (t u : E) : Prop := Valid sys .only g → R sys g t u
def nilC : Env := []
def pushC (a : E) (g : Env) : Env := a::g
def vx (i : Nat) : E := var i
def ap (a b : E) : E := app a b
def la (a b : E) : E := lam a b
def pa (a b : E) : E := pi a b

theorem empty : Valid sys .only [] := ⟨fun h => .ax h, fun h => by cases h⟩
theorem vs (g : Env) : V g star star := fun h => h.sorts True.intro
theorem ve (g : Env) (t u : E) (h : V [] t u) : V g t u := by
  intro w
  have p := transport (h empty) (σ := var) (Δ := g) ⟨w,fun h => by cases h⟩
  rwa [sub_id,sub_id] at p
theorem vz (g : Env) (t : E) : V (t::g) (var 0) (t.ren Nat.succ) := fun h => h.vars .zero
theorem lz (g : Env) (t : E) : Lookup (t::g) 0 (t.ren Nat.succ) := .zero
theorem ls (g : Env) (t u : E) (i : Nat) (p : Lookup g i u) :
  Lookup (t::g) (i+1) (u.ren Nat.succ) := .succ p
theorem vv (g : Env) (i : Nat) (t : E) (w : Lookup g i t) : V g (var i) t := fun h => h.vars w
theorem vp (g : Env) (a b x y : E)
    (p : V g a x) (r : Red x star) (q : V (a::g) b y) (s : Red y star) :
    V g (pi a b) star := by
  intro h
  have k : R sys g a (sort ()) := .reduce rfl (p h) r
  exact .prod k (.reduce rfl (q (h.extend k)) s) True.intro
theorem vl (g : Env) (a b t : E) (p : V g (pi a t) star) (q : V (a::g) b t) :
    V g (lam a b) (pi a t) := by
  intro h
  obtain ⟨_,d⟩ := domain (p h)
  exact .abs (q (h.extend d)) (p h)
theorem va (g : Env) (f a x y u v : E) (p : V g f x) (r : Red x (pi u v)) (q : V g a y)
    (s : Conv u y) : V g (app f a) (v.inst a) := by
  intro h
  obtain ⟨i,d,e⟩ := s.join
  exact .app (.reduce rfl (p h) (r.trans (.pi d .refl))) (.reduce rfl (q h) e)
theorem vr (g : Env) (f x y : E) (p : V g f x) (r : Red x y) : V g f y :=
  fun h => .reduce rfl (p h) r
''' + CONVERSIONS


ORDINARY_CLOSURE = r'''def target (m : E) := D sys [] m star
theorem certify (a b : E) (h : V [] a star) (r : Red a b) : target b :=
  Subject.reduction (Subject.sound (h empty)) r
end FrontierResearch.Check117
'''


TWO_SORTINGS = r'''
def target (m A : E) := R sys [] m star ∧ R sys [] A star
theorem certify (m A : E) (h : V [] m star) (k : V [] A star) : target m A :=
  ⟨h empty,k empty⟩
end FrontierResearch.Check117
'''


Q_RULES = r'''namespace FrontierResearch.Check117
open Tm Regular
abbrev E := Tm Unit
abbrev Env := List E
def sys : Spec Unit := ⟨fun _ _ => True, fun _ _ _ => True⟩
def star : E := sort ()
def head : E → Bool
  | var _ => true
  | app _ _ => true
  | _ => false
inductive Q : Env → E → E → Prop
  | ax {g} : Q g star star
  | var {g i T} : Lookup g i T → Q g (Tm.var i) T
  | pi {g a b} : Q g a star → Q (a::g) b star → Q g (Tm.pi a b) star
  | lam {g a b B} : Q g (Tm.pi a B) star → Q (a::g) b B → Q g (Tm.lam a b) (Tm.pi a B)
  | app {g f a A B T} : head f = true → Q g f (Tm.pi A B) → Q g a A →
      Red (B.inst a) T → Q g (Tm.app f a) T

variable {g : Env} {m x a b : E}
theorem Q.domain (d : Q g (Tm.pi a b) star) : Q g a star := by cases d; assumption
theorem Q.codomain (d : Q g (Tm.pi a b) star) : Q (a::g) b star := by cases d; assumption
theorem Q.r (d : Q g m x) (v : Valid sys .only g) : R sys g m x := by
  induction d with
  | ax => exact v.sorts True.intro
  | var l => exact v.vars l
  | pi _ _ u w => exact .prod (u v) (w (v.extend (u v))) True.intro
  | lam _ _ u w =>
    obtain ⟨_,z⟩ := Regular.domain (u v)
    exact .abs (w (v.extend z)) (u v)
  | app _ _ _ r u w => exact .reduce rfl (.app (u v) (w v)) r

def V (g : Env) (t u : E) : Prop := ∀ Δ : Env, Q (g ++ Δ) t u
def nilC : Env := []
def pushC (a : E) (g : Env) : Env := a::g
def vx (i : Nat) : E := var i
def ap (a b : E) : E := app a b
def la (a b : E) : E := lam a b
def pa (a b : E) : E := pi a b

theorem empty : Valid sys .only [] := ⟨fun h => .ax h, fun h => by cases h⟩
theorem vs (g : Env) : V g star star := fun _ => .ax
theorem thick (g d : Env) (t u : E) (p : V g t u) : V (g++d) t u := by
  intro w
  rw [List.append_assoc]
  exact p _
theorem lz (g : Env) (t : E) : Lookup (t::g) 0 (t.ren Nat.succ) := .zero
theorem ls (g : Env) (t u : E) (i : Nat) (p : Lookup g i u) :
  Lookup (t::g) (i+1) (u.ren Nat.succ) := .succ p
theorem vv (g : Env) (i : Nat) (t : E) (w : Lookup g i t) : V g (var i) t := by
  intro d
  apply Q.var
  induction w with
  | zero => exact .zero
  | succ _ ih => exact .succ ih
theorem vp (g : Env) (a b : E) (p : V g a star) (q : V (a::g) b star) :
    V g (pi a b) star := fun w => .pi (p w) (q w)
theorem vl (g : Env) (a b t : E) (p : V g (pi a t) star) (q : V (a::g) b t) :
    V g (lam a b) (pi a t) := fun w => .lam (p w) (q w)
theorem hh : true = true := rfl
theorem va (g : Env) (f a u v x : E) (p : V g f (pi u v)) (q : V g a u)
    (s : Red (v.inst a) x) (h : head f = true) : V g (app f a) x :=
  fun w => .app h (p w) (q w) s
theorem rr (x : E) : Red x x := .refl
theorem rt (a b c : E) (p : Red a b) (q : Red b c) : Red a c := .trans p q
theorem ra (a b c d : E) (p : Red a c) (q : Red b d) : Red (app a b) (app c d) := .app p q
theorem rl (a b c d : E) (p : Red a c) (q : Red b d) : Red (lam a b) (lam c d) := .lam p q
theorem rp (a b c d : E) (p : Red a c) (q : Red b d) : Red (pi a b) (pi c d) := .pi p q
theorem rb (a b c : E) : Red (app (lam a b) c) (b.inst c) := .beta

def I : E := pi star (pi (var 0) (var 1))
def ii : E := lam star (lam (var 0) (var 0))
def G : E := pi I star
theorem identQ : Q [] ii I :=
  .lam (.pi .ax (.pi (.var .zero) (.var (.succ .zero)))) (.lam
    (.pi (.var .zero) (.var (.succ .zero))) (.var .zero))
def target (u d : E) := Q [] u G ∧ Red (app u ii) d
theorem certify (u d : E) (h : V [] u G) (r : Red (app u ii) d) : target u d :=
  ⟨h [],r⟩
theorem expose {u d : E} (w : target u d) :
    R sys [] u G ∧ R sys [] (app u ii) star ∧ D sys [] d star := by
  have r := w.1.r empty
  have s : R sys [] (app u ii) star := .app r (identQ.r empty)
  exact ⟨r,s,Subject.reduction (Subject.sound s) w.2⟩
end FrontierResearch.Check117
'''

POSITIVE = {
    "historical": R_RULES + ORDINARY_CLOSURE,
    "hidden": R_RULES + TWO_SORTINGS,
    "edge": Q_RULES,
}

# Rebuild applications from earlier rows. All theorem declarations go
# through Lean.addDecl and the explicit axiom checks below.

READ_ROWS = r'''open Lean Elab Command
set_option maxHeartbeats 12000000 in
def check117 (code : String) (n : Name) : CommandElabM Unit := do
  let mut nodes : Array Expr := #[]
  let ns := `FrontierResearch.Check117
  for op in code.splitOn "\n" do
    if op.isEmpty then continue
    let k :: args := op.splitOn " " | throwError "bad row"
    let v := if k == "n" then mkNatLit (args.head!.toNat!) else
      mkAppN (mkConst (ns ++ k.toName)) (args.toArray.map (fun x => nodes[x.toNat!]!))
    nodes := nodes.push v
  logInfo m!"{nodes.size} instructions"
  liftCoreM do
    addDecl (.thmDecl {name := n,levelParams := [],type := nodes[nodes.size-2]!,value := nodes.back!})

set_option maxHeartbeats 12000000 in
run_cmd check117 ("
'''

# §117. Identify the two endpoints definitionally and eliminate both endings.

HISTORICAL = r'''open FrontierResearch FrontierResearch.Check117 FrontierResearch.Paired115
theorem endFailure117 {m : E}
    (yes : target m)
    (no : ∀ {x X : E}, Red m x → ¬ R sys [] x X) :
    (¬ Final sys [] m star) ∧ ¬ EP sys := by
  have h : ¬ Final sys [] m star := by
    rintro (r|⟨_,_,r,_,_⟩) <;> exact no .refl r
  exact ⟨h,fun k => h (k _ _ _ yes)⟩
set_option maxHeartbeats 2000000 in
theorem noEP117 : ¬ EP sys :=
  (endFailure117 (m := TARG117) ok117 (fun h => rawOne h)).2
#print axioms noEP117
'''

# §§118–119. The upper proof adapts the project Spines substitution proof.
# The graph and the two classes are the actual Pivotal and Alternating ones.

EDGE = r'''open FrontierResearch FrontierResearch.Check117 FrontierResearch.Paired115
theorem closedNegative118 {u d : E} (yes : target u d)
    (no : ∀ {x X : E}, Red d x → ¬ R sys [] x X) :
    Q [] u G ∧ R sys [] u G ∧ R sys [] (Tm.app u ii) star ∧
    D sys [] d star ∧ ¬ Root.Handles sys [] (Tm.app u ii) star := by
  obtain ⟨g,v,k⟩ := expose yes
  refine ⟨yes.1,g,v,k,?_⟩
  intro h
  obtain ⟨_,_,r,_,z⟩ := h yes.2
  exact no r z

set_option maxHeartbeats 2000000 in
theorem noH118 : ∃ u : E, Q [] u G ∧ R sys [] u G ∧ R sys [] (Tm.app u ii) star ∧
    D sys [] TARG118 star ∧ ¬ Root.Handles sys [] (Tm.app u ii) star :=
  ⟨_, closedNegative118 (d := TARG118) ok118 (fun h => closedTen h)⟩
#print axioms noH118
namespace FrontierResearch.Exact119
open Tm Regular Root Spines Alternating Collapse Check117
universe u
variable {S : Type u} {P : Spec S} {o : S} {Γ Δ Ξ : List (Tm S)}
  {g : Env} {x y u a b w t f : E} {m A B Z n Y X k : Tm S} {s : S}
  {σ : Nat → Tm S} {ρ : Nat → Nat} {J K : Pool S}

structure Diag (P : Spec S) (o : S) : Prop where
  ax : P.ax o o
  ru : P.rule o o o

def put (o : S) (σ : Nat → Tm S) (x : E) := (paint o x).sub σ

theorem smaller (h : Test P (usePool (high P)) Δ m A) :
    Test P (usePool (low P)) Δ m A :=
  fun _ _ p => h (p.mono (fun u => included P u))

theorem stest (g : Handles P Δ m (sort o)) : Test P (usePool K) Δ m (sort o) := by
  intro args U path
  cases path with
  | nil c => exact changeH g c
  | cons c =>
    obtain ⟨_,p,q⟩ := c.join
    obtain ⟨_,_,rfl,_⟩ := q.pi_inv
    cases p.fromSort

theorem neutral (v : Valid P .only Δ) (k : Stuck m) (h : Handles P Δ m A) :
    Test P (usePool (high P)) Δ m A := by
  intro args U path
  induction path generalizing m with
  | nil c => exact changeH h c
  | cons c _ _ ka _ i =>
    obtain ⟨r,p⟩ := neutralStep k (changeH h c) (ka.2.2.here v).empty
    exact i r p

theorem varSafe {i : Nat} (h : R P Γ (var i) A) :
    Safe P (usePool (high P)) Γ (var i) A := by
  intro Δ ρ w
  have v : ∀ {u}, Red (var (ρ i) : Tm S) u → u = var (ρ i) := by
    intro u r
    generalize e : (var (ρ i) : Tm S) = x at r
    rw [← e]
    induction r with
    | refl => exact e.symm
    | trans _ _ j k => exact k (j e).symm
    | _ => cases e
  apply neutral w.valid
  · intro L b q; cases v q
  intro U r
  cases v r
  exact ⟨_,_,.refl,.refl,w.only h⟩

structure Sub (P : Spec S) (o : S) (g : Env) (Δ : List (Tm S)) (σ : Nat → Tm S) : Prop where
  ok : Valid P .only Δ
  vars : ∀ {i A}, Lookup g i A → D P Δ (σ i) (put o σ A) ∧
      Safe P (usePool (high P)) Δ (σ i) (put o σ A)

theorem back {i : Nat} (h : Lookup (g.map (paint o)) i A) :
    ∃ x, Lookup g i x ∧ A = paint o x := by
  induction g generalizing i A with
  | nil => cases h
  | cons t ts ih =>
    cases h with
    | zero => exact ⟨_,.zero,(renames o _ Nat.succ).symm⟩
    | succ h =>
      obtain ⟨_,v,rfl⟩ := ih h
      exact ⟨_,.succ v,(renames o _ Nat.succ).symm⟩

theorem Sub.validMap (e : Sub P o g Δ σ) : MapTo P .ordinary (g.map (paint o)) Δ σ where
  valid := ⟨fun h => Subject.sound (e.ok.sorts h), fun h => Subject.sound (e.ok.vars h)⟩
  vars h := by
    obtain ⟨a,l,rfl⟩ := back h
    exact (e.vars l).1

theorem Sub.d (e : Sub P o g Δ σ) (r : Diag P o) (v : Valid sys .only g) (h : Q g x y) :
    D P Δ (put o σ x) (put o σ y) :=
  transport (intoSort o r.ax r.ru (Subject.sound (h.r v))) e.validMap

theorem Sub.move (e : Sub P o g Δ σ) (w : Future P Δ Ξ ρ) :
    Sub P o g Ξ (fun i => (σ i).ren ρ) where
  ok := w.valid
  vars h := by
    unfold put
    rw [← ren_sub]
    exact ⟨w.ordinary (e.vars h).1,(e.vars h).2.move w⟩

theorem Sub.up (e : Sub P o g Δ σ) (d : D P Δ (put o σ a) (sort o))
    (r : Red (put o σ a) X) (hx : R P Δ X (sort o)) :
    Sub P o (a::g) (X::Δ) (lift σ) where
  ok := e.ok.extend hx
  vars h := by
    have w : Future P Δ (X::Δ) Nat.succ :=
      ⟨e.ok.extend hx, fun g => .wk g (Subject.sound hx), fun g => .wk g hx⟩
    cases h with
    | zero =>
      unfold put
      rw [renames,sub_ren_succ]
      have c := Conv.symm (Conv.red (r.ren Nat.succ))
      exact ⟨.conv rfl (.start (Subject.sound hx)) (w.ordinary d) c,
        (varSafe (.start hx)).change c⟩
    | succ l =>
      unfold put
      rw [renames,sub_ren_succ]
      exact ⟨w.ordinary (e.vars l).1,(e.vars l).2.move w⟩

def plug (σ : Nat → Tm S) (n : Tm S) := fun i => (lift σ i).inst n

theorem plugSub (b n : Tm S) (σ : Nat → Tm S) :
    b.sub (plug σ n) = (b.sub (lift σ)).inst n := by
  rw [inst,sub_sub]; rfl

theorem Sub.plugging (e : Sub P o g Δ σ) (d : D P Δ n (put o σ a))
    (s : Safe P (usePool (high P)) Δ n (put o σ a)) :
    Sub P o (a::g) Δ (plug σ n) where
  ok := e.ok
  vars h := by
    cases h with
    | zero =>
      unfold put
      rw [renames,plugSub,sub_ren_succ,inst_ren_succ]
      exact ⟨d,s⟩
    | succ l =>
      unfold put
      rw [renames,plugSub,sub_ren_succ,inst_ren_succ]
      simp only [plug,lift,inst_ren_succ]
      exact e.vars l

def Good (P : Spec S) (o : S) (K : Pool S) (g : Env) (m T : E) :=
  ∀ ⦃Δ σ⦄, Sub P o g Δ σ → Test P (usePool K) Δ (put o σ m) (put o σ T)

theorem Good.safe (h : Good P o K g x y) (e : Sub P o g Δ σ) :
    Safe P (usePool K) Δ (put o σ x) (put o σ y) := by
  intro Ξ ρ w
  unfold put
  rw [ren_sub,ren_sub]
  exact h (e.move w)

theorem Good.atSort (h : Good P o K g x star) (e : Sub P o g Δ σ)
    (r : Red (put o σ x) Z) : ∃ M, Red Z M ∧ R P Δ M (sort o) := by
  obtain ⟨_,_,p,q,d⟩ := (h e).empty r
  change Red (sort o) _ at q
  rw [q.fromSort] at d
  exact ⟨_,p,d⟩

theorem components (c : Conv (pi A B) (pi X Y)) : Conv A X ∧ Conv B Y := by
  obtain ⟨_,p,q⟩ := c.join
  obtain ⟨_,_,rfl,a,b⟩ := p.pi_inv
  obtain ⟨_,_,e,x,y⟩ := q.pi_inv
  cases e
  exact ⟨.trans (.red a) (.symm (.red x)), .trans (.red b) (.symm (.red y))⟩

theorem product (r : Diag P o) (v : Valid sys .only g) (d : Q g a star)
    (ga : Good P o (low P) g a star) (gb : Good P o (low P) (a::g) b star) :
    Good P o (low P) g (pi a b) star := by
  intro Δ σ e
  apply stest (o := o)
  intro U z
  obtain ⟨_,_,rfl,ra,rb⟩ := Red.pi_inv (A := put o σ a) (B := put o (lift σ) b) z
  obtain ⟨_,p,ha⟩ := ga.atSort e ra
  obtain ⟨_,q,hb⟩ := gb.atSort (e.up (e.d r v d) (ra.trans p) ha) rb
  exact ⟨_,_,.pi p q,.refl,.prod ha hb r.ru⟩

theorem abstraction (r : Diag P o) (v : Valid sys .only g) (d : Q g a star)
    (ga : Good P o (low P) g a star) (gB : Good P o (low P) (a::g) y star)
    (gb : Good P o (low P) (a::g) b y) : Good P o (low P) g (lam a b) (pi a y) := by
  intro Δ σ e args U path
  cases path with
  | nil c =>
    refine changeH ?_ c
    intro W z
    obtain ⟨_,_,rfl,ra,rb⟩ := fromLam (A := put o σ a) (b := put o (lift σ) b) z
    obtain ⟨_,p,ha⟩ := ga.atSort e ra
    have ex := e.up (e.d r v d) (ra.trans p) ha
    obtain ⟨_,_,q,bw,hb⟩ := (gb ex).empty rb
    obtain ⟨_,wz,hz⟩ := gB.atSort ex bw
    exact ⟨_,_,.lam p q,.pi (ra.trans p) (bw.trans wz),
        .abs (.reduce rfl hb wz) (.prod ha hz r.ru)⟩
  | cons c _ da ka tail =>
    obtain ⟨dx,dy⟩ := components (A := put o σ a) (B := put o (lift σ) y) c
    have ha : D P Δ _ (put o σ a) := .conv rfl da (e.d r v d) dx.symm
    have body := gb (e.plugging ha ((openLow P ka).2.2.change dx.symm))
    unfold put at body
    rw [plugSub,plugSub] at body
    change Handles P Δ (feed (app (lam (put o σ a) (put o (lift σ) b)) _) _) _
    exact expandH (body (tail.change (convSub dy (single _)))) (feedRed .beta _)

theorem appl (f : D P Δ m (pi A B)) (d : D P Δ n A)
    (gf : Test P (usePool (high P)) Δ m (pi A B)) (ga : Safe P (usePool (low P)) Δ n A) :
    Test P (usePool (high P)) Δ (app m n) (B.inst n) := by
  rcases regular f with ⟨_,e⟩|⟨w,h⟩
  · cases e
  obtain ⟨_,k⟩ := domain h
  exact fun _ _ p => gf (.cons (.red .refl) h d ⟨d,⟨_,k⟩,ga⟩ p)

theorem runApp (r : Diag P o) (v : Valid sys .only g) (df : Q g f (pi x y))
    (da : Q g a x) (q : Red (y.inst a) t)
    (gf : Good P o (high P) g f (pi x y)) (ga : Good P o (low P) g a x) :
    Good P o (high P) g (app f a) t := by
  intro Δ σ e
  have z := (reduces o q).sub σ
  rw [instanceEq,sub_inst] at z
  exact (appl (A := put o σ x) (B := put o (lift σ) y)
      (e.d r v df) (e.d r v da) (gf e) (ga.safe e)).change (.red z)

def Fields (P : Spec S) (o : S) (g : Env) (x : E) :=
  ∀ {a b}, x = pi a b → Good P o (low P) g a star ∧ Good P o (low P) (a::g) b star

theorem certificate (r : Diag P o) (d : Q g x y) (v : Valid sys .only g) :
    Good P o (low P) g x y ∧
      (head x = true → Good P o (high P) g x y) ∧ Fields P o g x := by
  induction d with
  | ax =>
    refine ⟨?_,(by intro h; cases h),by intro _ _ h; cases h⟩
    intro Δ σ e
    apply stest (o := o)
    intro U z
    change Red (sort o) U at z
    cases z.fromSort
    exact ⟨_,_,.refl,.refl,e.ok.sorts r.ax⟩
  | @var g i t l =>
    have p : Good P o (high P) g (var i) t :=
      fun _ _ e => (e.vars l).2.here e.ok
    exact ⟨fun _ _ e => smaller (p e),fun _ => p,by intro _ _ h; cases h⟩
  | pi h _ i j =>
    have a := (i v).1
    have b := (j (v.extend (h.r v))).1
    exact ⟨product r v h a b,(by intro h; cases h),by intro _ _ h; cases h; exact ⟨a,b⟩⟩
  | lam p _ i j =>
    obtain ⟨a,b⟩ := (i v).2.2 rfl
    exact ⟨abstraction r v p.domain a b (j (v.extend (p.domain.r v))).1,
      (by intro h; cases h),by intro _ _ h; cases h⟩
  | app h d z q i j =>
    have p := runApp r v d z q ((i v).2.1 h) (j v).1
    exact ⟨fun _ _ e => smaller (p e),fun _ => p,by intro _ _ h; cases h⟩

theorem upper (r : Diag P o) (d : Q [] x y) (k : Q [] y star) :
    high P ⟨[],paint o x,paint o y⟩ := by
  refine ⟨intoSort o r.ax r.ru (Subject.sound (d.r empty)),
    ⟨o,intoSort o r.ax r.ru (Subject.sound (k.r empty))⟩,?_⟩
  have e : Sub P o [] [] Tm.var := ⟨⟨fun f => .ax f,fun h => by cases h⟩,by intro _ _ h; cases h⟩
  have t := (certificate r d empty).1.safe e
  simpa only [put,sub_id] using t

#print axioms upper

def Rigid (m : Tm S) := ∀ {z}, Red m z → z = m

theorem Rigid.var {i : Nat} : Rigid (Tm.var i : Tm S) := by
  intro z p
  generalize f : (Tm.var i : Tm S) = n at p
  rw [← f]
  induction p with
  | refl => exact f.symm
  | trans _ _ ih j => exact j (ih f).symm
  | _ => cases f

theorem rigidQ (d : Q g x y) (o : S) :
    Rigid (paint o x) ∧ (head x = true → Stuck (paint o x)) := by
  induction d with
  | ax => exact ⟨fun r => Red.fromSort (s := o) r, by intro h; cases h⟩
  | var =>
    refine ⟨Rigid.var,?_⟩
    intro _ _ _ p
    cases Rigid.var p
  | pi _ _ i j =>
    refine ⟨?_,by intro h; cases h⟩
    intro z p
    obtain ⟨_,_,rfl,ra,rb⟩ := Red.pi_inv p
    rw [i.1 ra,j.1 rb]
    rfl
  | @lam g a b t z _ i j =>
    refine ⟨?_,by intro h; cases h⟩
    intro k p
    obtain ⟨_,_,rfl,ra,rb⟩ := fromLam p
    have w : pi _ (paint o t) = paint o (pi a t) := i.1 (.pi ra .refl)
    have r := (Tm.pi.inj w).1
    rw [r,j.1 rb]
    rfl
  | @app g f a A B T h _ _ _ i j =>
    have st : Stuck (paint o f) := i.2 h
    have hx : Rigid (paint o (Tm.app f a)) := by
      intro k p
      obtain ⟨_,_,r,s,e|⟨_,_,rfl,_⟩⟩ := fromApp p
      · rw [e,i.1 r,j.1 s]
        rfl
      · exact (st r).elim
    exact ⟨hx,by intro h _ _ p; cases hx p⟩

def i₀ (o : S) := paint o ii
def I₀ (o : S) := paint o I
def G₀ (o : S) := paint o G
def self (o : S) : Node S := ⟨[],i₀ o,I₀ o⟩
def more (P : Spec S) (o : S) (m : Tm S) := Pivotal.add (low P) ⟨[],m,G₀ o⟩

theorem iy : Q [] I star := .pi .ax (.pi (.var .zero) (.var (.succ .zero)))
theorem gy : Q [] G star := .pi iy .ax
theorem ip (r : Diag P o) : R P [] (i₀ o) (I₀ o) := intoSort o r.ax r.ru (identQ.r empty)
theorem it (r : Diag P o) : R P [] (I₀ o) (sort o) := intoSort o r.ax r.ru (iy.r empty)
theorem gt (r : Diag P o) : R P [] (G₀ o) (sort o) := intoSort o r.ax r.ru (gy.r empty)
theorem init (P : Spec S) : Valid P .only [] := ⟨fun h => .ax h,fun h => by cases h⟩
theorem singleH (p : Rigid m) (h : R P Γ m A) : Handles P Γ m A := by
  intro z q
  cases p q
  exact ⟨_,_,.refl,.refl,h⟩

theorem ge (r : Diag P o) : low P ⟨[],G₀ o,sort o⟩ := by
  apply close P
  refine ⟨Subject.sound (gt r),⟨o,.ax r.ax⟩,?_⟩
  intro Δ ρ w
  exact stest (o := o) (singleH (rigidQ gy o).1 (w.only (gt r)))

theorem plusHigh (h : high P ⟨[],m,G₀ o⟩) : Incl (more P o m) (high P) := by
  rintro z (p|rfl)
  · exact included P p
  · exact h

theorem noPi (c : Conv (sort o) (pi A B)) : False := by
  obtain ⟨_,p,q⟩ := c.join
  obtain ⟨_,_,rfl,_⟩ := q.pi_inv
  cases p.fromSort

theorem nextLow {args : List (Tm S)} {U : Tm S}
    (h : Spine P (usePool (more P o m)) Δ (G₀ o) args U) :
    Spine P (usePool (low P)) Δ (G₀ o) args U := by
  cases h with
  | nil c => exact .nil c
  | @cons _ n A B z l s c p d j k =>
    have q := components (A := I₀ o) (B := sort o) c
    have b : low P ⟨Δ,n,A⟩ := by
      rcases j with b|b
      · exact b
      · have e : A = G₀ o := congrArg Node.type b
        rw [e] at q
        exact (noPi (o := o) (components (A := sort o) (X := I₀ o) q.1).1).elim
    refine .cons c p d b ?_
    cases k with
    | nil c => exact .nil c
    | cons c =>
      have w : Conv (sort o) (B.inst n) := convSub q.2 (single n)
      exact (noPi (w.trans c)).elim

theorem present (dg : Diag P o) (v : Valid P .only Δ) (upper : high P ⟨[],m,G₀ o⟩)
    (h : Handles P Δ A (sort o)) :
    Test P (usePool (more P o m)) Δ (lam A (var 0)) (pi A (A.ren Nat.succ)) := by
  intro args T z
  cases z with
  | nil c =>
    refine changeH ?_ c
    intro Z r
    obtain ⟨_,_,rfl,d,y⟩ := fromLam r
    cases Rigid.var y
    obtain ⟨X,_,t,k,a⟩ := h d
    rw [k.fromSort] at a
    exact ⟨_,_,.lam t .refl,.pi (d.trans t) ((d.trans t).ren _),
      .abs (.start a) (.prod a (.wk a a) dg.ru)⟩
  | @cons _ n X B T l s c p d j k =>
    obtain ⟨dx,dy⟩ := components c
    have cy : Conv ((A.ren Nat.succ).inst n) (B.inst n) := convSub dy (single n)
    rw [inst_ren_succ] at cy
    have tail := k.change (dx.symm.trans cy)
    suffices q : Handles P Δ (feed n l) T from
      fun {_} j => expandH q (feedRed (m := app (lam A (var 0)) n) .beta l) j
    rcases j with a|a
    · exact ((openLow P a).2.2.here v) (tail.mono (fun f => plusHigh upper f))
    · change (⟨Δ,n,X⟩ : Node S) = ⟨[],m,G₀ o⟩ at a
      cases a
      exact (upper.2.2.here v) (nextLow tail)

theorem before (r : Diag P o) (h : high P ⟨[],m,G₀ o⟩) :
    F P (more P o m) (self o) := by
  refine ⟨Subject.sound (ip r),⟨o,Subject.sound (it r)⟩,?_⟩
  intro Δ ρ w
  change Test P (usePool (more P o m)) Δ (i₀ o) (I₀ o)
  intro args U path
  cases path with
  | nil c => exact changeH (singleH (rigidQ identQ o).1 (w.only (ip r))) c
  | @cons _ n A B T l s c p d j k =>
    have q := components (A := sort o) (B := pi (var 0) (var 1)) c
    have g : high P ⟨Δ,n,A⟩ := plusHigh h j
    have d : Handles P Δ n (sort o) := changeH (g.2.2.here w.valid).empty q.1.symm
    have tail : Spine P (usePool (more P o m)) Δ (pi n (n.ren Nat.succ)) l U :=
      k.change (convSub q.2 (single n))
    have z : Red (app (i₀ o) n) (lam n (var 0)) := .beta
    exact fun {_} f => expandH (present r w.valid h d tail) (feedRed z l) f

theorem opens (r : Diag P o) (h : high P ⟨[],m,G₀ o⟩)
    (no : ¬Handles P [] (app m (i₀ o)) (sort o)) :
    Pivotal.Edge P (self o) (self o) := by
  have incl : Incl (low P) (more P o m) := fun _ t => Or.inl t
  have b := before r h
  have hi : high P (self o) := anti P incl b
  refine ⟨_,incl,plusHigh h,hi,b,?_⟩
  intro t
  have q : D P [] (pi (G₀ o) ((G₀ o).ren Nat.succ)) (sort o) :=
    .prod (Subject.sound (gt r)) (.wk (Subject.sound (gt r)) (Subject.sound (gt r))) r.ru
  have spine : Spine P (usePool (Pivotal.add (more P o m) (self o))) [] (I₀ o)
      [G₀ o,m,i₀ o] (sort o) := by
    refine .cons (.red .refl) (Subject.sound (it r)) (Subject.sound (gt r))
       (Or.inl (Or.inl (ge r))) ?_
    refine .cons (.red .refl) q h.1 (Or.inl (Or.inr rfl)) ?_
    change Spine P _ [] (((G₀ o).ren Nat.succ).inst m) _ _
    rw [inst_ren_succ]
    exact .cons (.red .refl) (Subject.sound (gt r)) (Subject.sound (ip r))
       (Or.inr rfl) (.nil (.red .refl))
  have step : Red (app (i₀ o) (G₀ o)) (lam (G₀ o) (var 0)) := .beta
  have step' : Red (app (app (i₀ o) (G₀ o)) m) m := .trans (.app step .refl) .beta
  have path : Red (feed (i₀ o) [G₀ o,m,i₀ o]) (app m (i₀ o)) := .app step' .refl
  exact no (fun {_} q => t.2.2.here (init P) spine (path.trans q))

theorem erasePut (o : S) (t : E) : erase (paint o t) = t := by
  induction t <;> simp only [erase, paint, *] <;> rfl

theorem restrict (h : Handles P [] (paint o t) (sort o)) :
    Handles sys [] t star := by
  intro k r
  obtain ⟨v,w,a,b,f⟩ := h (reduces o r)
  have p := reduces () a
  change Red (erase (paint o k)) _ at p
  rw [erasePut] at p
  exact ⟨_,_,p,reduces () b,typing f⟩

theorem atFixed (r : Diag P o) (d : Q [] t G)
    (n : ¬ Handles sys [] (app t ii) star) :
    Pivotal.Edge P (self o) (self o) := by
  apply opens r (upper r d gy)
  exact fun h => n (restrict (t := app t ii) h)

#print axioms atFixed
end FrontierResearch.Exact119

open FrontierResearch.Exact119
universe v119
theorem fixed119 {S : Type v119} {P : Spec S} {e : S}
    (a : P.ax e e) (p : P.rule e e e) :
    (∃ g : Tm S, Rigid g ∧ R P [] g (G₀ e) ∧ Alternating.high P ⟨[],g,G₀ e⟩ ∧
       ¬ Root.Handles P [] (Tm.app g (i₀ e)) (Tm.sort e)) ∧
    Pivotal.Edge P
      ⟨[],.lam (.sort e) (.lam (.var 0) (.var 0)),.pi (.sort e) (.pi (.var 0) (.var 1))⟩
      ⟨[],.lam (.sort e) (.lam (.var 0) (.var 0)),.pi (.sort e) (.pi (.var 0) (.var 1))⟩ ∧
    ¬ EP P := by
  have r : Diag P e := ⟨a,p⟩
  obtain ⟨u,d,ru,_,_,n⟩ := noH118
  have hu := upper r d gy
  have c := atFixed r d n
  refine ⟨⟨_,(rigidQ d e).1,Collapse.intoSort e a p ru,hu,?_⟩,c,?_⟩
  · exact fun h => n (restrict (t := Tm.app u ii) h)
  · intro ep
    have q := (Pivotal.endpoints c).1
    exact q.2 (Alternating.collapse ep q.1)

#print axioms fixed119
'''

# §§120–121. One step under six binders and the hidden-product wrapper.

COMMON_ARM = r'''variable {Γ Δ : Env} {C A H b x y t T X U V W : E}
  {n i : Nat} {ρ : Nat → Nat}

def arr (y : E) : E := pi star (y.ren Nat.succ)
def arm (a t : E) : E :=
  app ((lam a t).ren Nat.succ) (var 0)

theorem proj : (t.ren (under Nat.succ)).inst (var 0) = t := by
  have q : (fun i => (single (var 0) (under Nat.succ i) : E)) = Tm.var := by
    funext i; cases i <;> rfl
  rw [inst,sub_ren,q,sub_id]

theorem armRed (a t : E) : Red (arm a t) t := by
  have q := Red.beta (A := a.ren Nat.succ) (b := t.ren (under Nat.succ)) (a := var 0)
  rwa [proj] at q

inductive Shorten : Nat → E → E → Prop
  | last {w z} : Shorten 1 (pi w (arm w z)) (pi w z)
  | cons {p x y n} : Shorten n x y → Shorten (n+1) (pi p x) (pi p y)

theorem Shorten.red (s : Shorten n A H) : Red A H := by
  induction s with
  | last => exact .pi .refl (armRed _ _)
  | cons _ i => exact .pi .refl i

theorem arrRed (q : Red b t) : Red (arr b) (arr t) := .pi .refl (q.ren _)
theorem arrRen (x : E) (ρ : Nat → Nat) : (arr x).ren ρ = arr (x.ren ρ) := by
  simp only [arr,star,ren,ren_ren]
  rfl

theorem asrt (q : R sys Γ x star) : R sys Γ (arr x) star := by
  have k : R sys Γ star star := (valid q).sorts (s := ()) (t := ()) True.intro
  exact .prod k (.wk q k) True.intro

theorem armTy (q : R sys Γ A star) (p : R sys (A::Γ) t star)
    (j : R sys Γ H star) (d : Red A H) : R sys (H::Γ) (arm A t) star := by
  have l : R sys Γ (lam A t) (pi A star) :=
    .abs (s := ()) p (.prod q ((valid p).sorts (t := ()) True.intro) True.intro)
  exact .app (.reduce rfl (.wk l j) (.pi (d.ren Nat.succ) .refl)) (.start j)

theorem rootPi (z : Red (app (lam A b) x) (pi T U)) :
    Red (b.inst x) (pi T U) := by
  obtain ⟨_,_,p,q,e|⟨_,_,rfl,r⟩⟩ := fromApp z
  · cases e
  obtain ⟨_,_,e,_,s⟩ := fromLam p
  cases e
  exact .trans (s.sub (single x)) (.trans (arg _ q) r)

theorem armPi (z : Red ((arm A b).ren ρ) (pi T U)) : Red (b.ren ρ) (pi T U) := by
  unfold arm at z
  simp only [ren] at z
  have p := rootPi z
  change Red (((b.ren (under Nat.succ)).ren (under ρ)).inst ((Tm.var 0).ren ρ)) _ at p
  rw [← ren_inst,proj] at p
  exact p

theorem follows (l : Lookup Δ i X) (d : Red ((arm A (arr b)).ren ρ) X)
    (h : R sys Δ (app (var i) star) T) : Red (b.ren ρ) T := by
  obtain ⟨_,_,u,_,z⟩ := Pair.appInv h
  have k := armPi (d.trans (Pair.varInv u l))
  rw [arrRen] at k
  obtain ⟨_,_,e,_,j⟩ := k.pi_inv
  cases e
  have v := j.sub (single star)
  change Red (((b.ren ρ).ren Nat.succ).inst star) _ at v
  rw [inst_ren_succ] at v
  exact v.trans z

def inner : E := lam star (app (var 1) star)
def singleUse (A b : E) := lam (arm A (arr b)) inner
def expected (A b : E) := pi (arm A (arr b)) (arr (b.ren Nat.succ))

theorem old (q : R sys Γ A star) (p : R sys (A::Γ) b star) :
    R sys (A::Γ) (singleUse A b) (expected A b) := by
  have w := armTy q (asrt p) q .refl
  have z := (armRed A (arr b)).ren Nat.succ
  rw [arrRen] at z
  have u := Has.reduce rfl (.start w) z
  have e : R sys (arm A (arr b)::A::Γ) star star := (valid u).sorts True.intro
  have k : R sys (arm A (arr b)::A::Γ) (app (var 0) star) (b.ren Nat.succ) := by
    have z : R sys _ (app (var 0) star) (((b.ren Nat.succ).ren Nat.succ).inst star) := .app u e
    rwa [inst_ren_succ] at z
  have prod := asrt (.wk p w)
  exact .abs (s := ()) (.abs (.wk k e) prod) (.prod w prod True.intro)
'''


INNER_EQ = r'''theorem innerEq (q : Red inner x) : x = inner := by
  obtain ⟨_,_,rfl,a,p⟩ := fromLam q
  rw [a.fromSort]
  obtain ⟨_,rfl,g⟩ := appvar p
  rw [g.fromSort]
  rfl

'''


HIDDEN = r'''namespace FrontierResearch.Hidden120
open Tm Regular Root Check117 Paired115
''' + COMMON_ARM + r'''theorem hitUp (k : hit Γ b) (x : E) : hit (x::Γ) (b.ren Nat.succ) := by
  rw [ren_as_sub]
  apply Semi.pass k
  exact fun i h => ⟨_,h.wk x,.plain⟩

theorem hit2 (c : Scheme C) (h : Scheme H) (k : Semi either b) : hit [H,C] b := by
  have u : Semi (ok [H,C]) (b.sub var) := by
    apply k.pass
    rintro i (rfl|rfl)
    · have a : ok [C] 0 := ⟨_,_,.zero,c.ren Nat.succ,.refl⟩
      exact ⟨_,a.wk H,.plain⟩
    · exact ⟨_,⟨_,_,.zero,h.ren Nat.succ,.refl⟩,.plain⟩
  rwa [sub_id] at u

''' + INNER_EQ + r'''theorem lose (k : hit Γ b) (q : Red (singleUse A b) x) (h : R sys Γ x T) : False := by
  obtain ⟨W,_,rfl,z,f⟩ := fromLam q
  cases innerEq f
  obtain ⟨_,_,_,p,_⟩ := Repair.generation h
  obtain ⟨u,_,_,d,r⟩ := Repair.generation p
  obtain ⟨_,v⟩ := codomain r
  have l : Lookup (star::W::Γ) 1 ((W.ren Nat.succ).ren Nat.succ) := .succ .zero
  have z' := (z.ren Nat.succ).ren Nat.succ
  rw [ren_ren] at z'
  have y := follows l z' d
  rw [← ren_ren] at y
  exact never (hitUp (hitUp k W) star) y v

def Reject (g : Env) (t : E) := ∀ ⦃x T⦄, Red t x → ¬ R sys g x T

def Out (C A H b : E) :=
  Shorten 6 A H ∧ R sys [C] A star ∧ R sys [C] H star ∧
  R sys [] (pi C (pi A b)) star ∧ D sys [] (pi C (pi H b)) star ∧
  Reject [] (pi C (pi H b)) ∧
  R sys [H,C] (arm A b) star ∧ R sys [H,C] (arm A (arr b)) star ∧
  Reject [H,C] b ∧
  R sys [A,C] (singleUse A b) (expected A b) ∧
  D sys [H,C] (singleUse A b) (expected A b) ∧
  Reject [H,C] (singleUse A b) ∧ ¬ Final sys [H,C] (singleUse A b) (expected A b)

theorem conclude (p : target (pi C (pi A b)) H) (sn : Shorten 6 A H)
    (c : Scheme C) (h : Scheme H) (j : Semi either b) : Out C A H b := by
  obtain ⟨_,pc⟩ := domain p.1
  obtain ⟨_,m⟩ := codomain p.1
  obtain ⟨_,pa⟩ := domain m
  obtain ⟨_,pb⟩ := codomain m
  have k := hit2 c h j
  have ph : R sys [C] H star := ve [C] H star (fun _ => p.2) (valid pa)
  have r := sn.red
  have s := old pa pb
  have n := Subject.narrow (.cons .same r ph) (Subject.sound s)
  refine ⟨sn,pa,ph,p.1,Subject.reduction (Subject.sound p.1) (.pi .refl (.pi r .refl)),
    fun _ _ q => two c h j q,armTy pa pb ph r,armTy pa (asrt pb) ph r,
    fun _ _ q => never k q,s,n,fun _ _ q => lose k q,?_⟩
  rintro (p|⟨_,_,p,_,_⟩) <;> exact lose k .refl p

#print axioms conclude
end FrontierResearch.Hidden120
'''


LAST_STEP = r'''open FrontierResearch FrontierResearch.Paired115 FrontierResearch.Hidden120
open Lean Elab Command
set_option maxHeartbeats 2000000 in
run_cmd liftCoreM do
  let s := mkAppN (mkConst ``Shorten.last) #[mkConst ``@W@,mkConst ``@B@]
  let t := mkAppN (mkConst ``Shorten) #[mkNatLit 1,mkConst ``@X@,mkConst ``@Y@]
  addDecl (.thmDecl {name := `end120, levelParams := [], type := t, value := s})
theorem last120 : Shorten 6 @A@ @H@ := .cons (.cons (.cons (.cons (.cons end120))))
#print axioms last120
set_option maxHeartbeats 2000000 in
run_cmd liftCoreM do
  let args := #[mkConst ``@C@,mkConst ``@A@,mkConst ``@H@,mkConst ``@J@]
  let h := #[mkConst ``ok120, mkConst ``last120, mkConst ``rawOneC,mkConst ``rawOneH,mkConst ``rawOnem]
  let proof := mkAppN (mkConst ``conclude) (args ++ h)
  let ty := mkAppN (mkConst ``Out) args
  addDecl (.thmDecl {name := `loss120, levelParams := [], type := ty, value := proof})
#check loss120
#print axioms loss120
'''

# §§123–124. Normality includes the annotations. The two possible
# first contractions of each arm are both covered in NORMAL_LOSS.

NORMAL_RULES = r'''namespace FrontierResearch.Check117
open Tm Regular ExtraArgument.Fixed
abbrev E := Tm Unit
abbrev Env := List E
def sys : Spec Unit := ⟨fun _ _ => True, fun _ _ _ => True⟩
def star : E := sort ()
def V (g : Env) (t u : E) : Prop := ∀ d : Env, Valid sys .only (g++d) → R sys (g++d) t u
def nilC : Env := []
def pushC (a : E) (g : Env) : Env := a::g
def vx (i : Nat) : E := var i
def ap (a b : E) : E := app a b
def la (a b : E) : E := lam a b
def pa (a b : E) : E := pi a b
def head : E → Bool
  | var _ => true
  | app _ _ => true
  | _ => false

theorem ns : NF star := .sort
theorem nv (n : Nat) : NF (var n : E) := .var
theorem np (a b : E) (u : NF a) (v : NF b) : NF (pi a b) := .pi u v
theorem nl (a b : E) (u : NF a) (v : NF b) : NF (lam a b) := .lam u v
theorem nh : true = true := rfl
theorem na (a b : E) (u : NF a) (v : NF b) (z : head a = true) : NF (app a b) := by
  refine .app u v ?_
  intro _ _ p
  cases p
  cases z

theorem empty : Valid sys .only [] := ⟨fun h => .ax h, fun h => by cases h⟩
theorem vs (g : Env) : V g star star := fun _ h => h.sorts True.intro
theorem thick (g d : Env) (t u : E) (p : V g t u) : V (g++d) t u := by
  intro w
  rw [List.append_assoc]
  exact p _
theorem lz (g : Env) (t : E) : Lookup (t::g) 0 (t.ren Nat.succ) := .zero
theorem ls (g : Env) (t u : E) (i : Nat) (p : Lookup g i u) :
  Lookup (t::g) (i+1) (u.ren Nat.succ) := .succ p
theorem vv (g : Env) (i : Nat) (t : E) (w : Lookup g i t) : V g (var i) t := by
  intro d v
  apply v.vars
  clear v
  induction w with
  | zero => exact .zero
  | succ _ ih => exact .succ ih
theorem vp (g : Env) (a b x y : E)
    (p : V g a x) (r : Red x star) (q : V (a::g) b y) (s : Red y star) :
    V g (pi a b) star := by
  intro d h
  have k : R sys (g++d) a (sort ()) := .reduce rfl (p d h) r
  exact .prod k (.reduce rfl (q d (h.extend k)) s) True.intro
theorem vl (g : Env) (a b t : E) (p : V g (pi a t) star) (q : V (a::g) b t) :
    V g (lam a b) (pi a t) := by
  intro d h
  obtain ⟨_,s⟩ := domain (p d h)
  exact .abs (q d (h.extend s)) (p d h)
theorem va (g : Env) (f a x y u v : E) (p : V g f x) (r : Red x (pi u v)) (q : V g a y)
    (s : Conv u y) : V g (app f a) (v.inst a) := by
  intro d h
  obtain ⟨i,t,e⟩ := s.join
  exact .app (.reduce rfl (p d h) (r.trans (.pi t .refl))) (.reduce rfl (q d h) e)
''' + CONVERSIONS + r'''
def term (C H A b : E) := pi C (pi H (pi A b))
def target (C H A b : E) := R sys [] (term C H A b) star ∧ NF (term C H C b)
theorem certify (C H A b : E) (p : V [] (term C H A b) star)
    (v : NF (term C H C b)) : target C H A b := ⟨p [] empty,v⟩
end FrontierResearch.Check117
'''


NORMAL_OPEN = r'''namespace FrontierResearch.Hidden120
open Tm Regular Root Check117 Paired115 ExtraArgument.Fixed
'''


NORMAL_LOSS = r'''
def NoR (Γ : Env) (m : E) := ∀ {Z}, R sys Γ m Z → False

def singleField (b : E) := ∃ K f a x c u y w,
  b = pi K (app f (lam star (sixA (var 2) a x c u y w))) ∧
    Trail 3 u ∧ Trail 4 w

theorem failBody (c : Scheme C) (h : Scheme H) (s : singleField b) :
    NoR [C,H,C] b := by
  obtain ⟨K,f,a,x,g,u,y,w,rfl,p,q⟩ := s
  intro Z r
  obtain ⟨_,j⟩ := codomain r
  obtain ⟨_,_,_,lp,_⟩ := Pair.appInv j
  obtain ⟨_,_,_,t,r⟩ := Repair.generation lp
  obtain ⟨_,z⟩ := codomain r
  have i : ok [C] 0 := ⟨_,_,.zero,c.ren Nat.succ,.refl⟩
  have d : ok [H,C] 0 := ⟨_,_,.zero,h.ren Nat.succ,.refl⟩
  have new : ok [C,H,C] 0 := ⟨_,_,.zero,c.ren Nat.succ,.refl⟩
  obtain ⟨_,_,v,e,b⟩ := (new.wk K).wk star
  have u' := pathR t (.app (.app (.app (.app (.app (.app .var)))))) v
    (.push (.push (.push (.push (.push (.push .done))))))
  have lost := passSix e ⟨3,((d.wk C).wk K).wk star,p⟩
    ⟨4,(((i.wk H).wk C).wk K).wk star,q⟩ (u'.back b)
  exact (evades works (relax z)).no lost

theorem failClose (z : NoR [C,H,C] b) : NoR [] (term C H C b) := by
  intro T p
  obtain ⟨_,q⟩ := codomain p
  obtain ⟨_,q⟩ := codomain q
  obtain ⟨_,q⟩ := codomain q
  exact z q

theorem NoR.shift (z : NoR Γ b) (v : Valid sys .only Γ) (A : E) :
    NoR (A::Γ) (b.ren Nat.succ) := by
  intro T k
  have l := Thin.drop v k (m := b) .refl
  rw [Thin.lower] at l
  exact z l

theorem NoR.arr (z : NoR Γ b) (v : Valid sys .only Γ) : NoR Γ (arr b) := by
  intro T k
  obtain ⟨_,l⟩ := codomain k
  exact z.shift v star l

theorem failUse (z : NoR Γ b) (n : NF b) (v : Valid sys .only Γ)
    (d : Red (singleUse A b) x) : NoR Γ x := by
  intro T h
  obtain ⟨W,_,rfl,q,f⟩ := fromLam d
  cases innerEq f
  obtain ⟨_,_,_,p,u⟩ := Repair.generation h
  obtain ⟨_,_,_,a,j⟩ := Repair.generation p
  obtain ⟨_,r⟩ := codomain j
  obtain ⟨_,g⟩ := domain u
  have l : Lookup (star::W::Γ) 1 ((W.ren Nat.succ).ren Nat.succ) := .succ .zero
  have d := (q.ren Nat.succ).ren Nat.succ
  rw [ren_ren] at d
  have w := follows l d a
  rw [← ren_ren] at w
  rw [((n.ren _).ren _).frozen w] at r
  exact NoR.shift (z.shift v W) (v.extend g) star r

theorem pullRen (r : Red (b.ren ρ) x) : ∃ y, Red b y ∧ x = y.ren ρ := by
  refine r.preserve (Q := fun x => ∃ y, Red b y ∧ x = y.ren ρ) ?_ ⟨_,.refl,rfl⟩
  rintro _ _ ⟨y,q,rfl⟩ p
  obtain ⟨_,k,d⟩ := Subject.pull y _ p
  exact ⟨_,q.trans k.red,d⟩

theorem armInv (n : NF t) (r : Red (arm A t) x) : x = t ∨ ∃ y, Red A y ∧ x = arm y t := by
  obtain ⟨_,_,p,q,k⟩ := fromApp r
  obtain ⟨_,_,rfl,u,w⟩ := fromLam p
  cases NF.var.frozen q
  obtain ⟨D,l,rfl⟩ := pullRen u
  cases (n.ren (under Nat.succ)).frozen w
  rcases k with e|⟨_,_,e,z⟩
  · exact .inr ⟨D,l,e⟩
  · cases e
    rw [proj] at z
    exact .inl (n.frozen z)

def Only (m n : E) := ∀ {t}, Red m t → t = m ∨ t = n

theorem Shorten.only (s : Shorten n A C) (v : NF C) : Only A C := by
  induction s with
  | last =>
    cases v with
    | pi i j =>
      intro T p
      obtain ⟨_,_,rfl,k,q⟩ := p.pi_inv
      rw [i.frozen k]
      rcases armInv j q with rfl|⟨_,y,rfl⟩
      · exact .inr rfl
      · rw [i.frozen y]
        exact .inl rfl
  | cons _ ih =>
    cases v with
    | pi i j =>
      intro T p
      obtain ⟨_,_,rfl,k,q⟩ := p.pi_inv
      rw [i.frozen k]
      rcases ih j q with rfl|rfl
      · exact .inl rfl
      · exact .inr rfl

theorem exactIll (q : R sys Γ C star) (bad : NoR (C::Γ) b) :
    NoR (C::Γ) (arm C b) := by
  intro U p
  obtain ⟨_,_,k,_,_⟩ := Pair.appInv p
  obtain ⟨_,_,_,h,_⟩ := Repair.generation k
  have u := instantiate h (.start q)
  rw [proj] at u
  exact bad u

def Fall (Γ : Env) (m t : E) :=
  R sys Γ m star ∧ Red m t ∧ NF t ∧ NoR Γ t ∧
    ∀ {z}, Red m z → z ≠ m → NoR Γ z

theorem hidden (a : R sys Γ A star) (c : R sys Γ C star) (n : NF C)
    (k : Shorten 6 A C) (p : R sys (A::Γ) b star) (w : NF b) (bad : NoR (C::Γ) b) :
    Fall (C::Γ) (arm A b) b := by
  refine ⟨armTy a p c k.red,armRed _ _,w,bad,?_⟩
  intro z r nz
  rcases armInv w r with rfl|⟨_,q,rfl⟩
  · exact bad
  rcases k.only n q with rfl|rfl
  · exact (nz rfl).elim
  · exact exactIll c bad

theorem same (k : Shorten 6 A C) (v : NF (term C H C b)) :
    Only (term C H A b) (term C H C b) := by
  cases v with | pi nc v =>
    cases v with | pi nh v =>
      cases v with | pi _ nb =>
        intro y p
        obtain ⟨_,_,rfl,q,t⟩ := p.pi_inv
        obtain ⟨_,_,rfl,u,t⟩ := t.pi_inv
        obtain ⟨_,_,rfl,f,z⟩ := t.pi_inv
        rw [nc.frozen q,nh.frozen u,nb.frozen z]
        rcases k.only nc f with rfl|rfl
        · exact .inl rfl
        · exact .inr rfl

def Result (C H A b : E) :=
  Shorten 6 A C ∧
  Fall [] (term C H A b) (term C H C b) ∧
  D sys [] (term C H C b) star ∧ ¬ Final sys [] (term C H C b) star ∧
  R sys [H,C] A star ∧ R sys [H,C] C star ∧
  NF C ∧ NF H ∧
  Fall [C,H,C] (arm A b) b ∧
  Fall [C,H,C] (arm A (arr b)) (arr b) ∧
  R sys [A,H,C] (singleUse A b) (expected A b) ∧
  D sys [C,H,C] (singleUse A b) (expected A b) ∧
  (∀ {x}, Red (singleUse A b) x → NoR [C,H,C] x) ∧
  ¬ Final sys [C,H,C] (singleUse A b) (expected A b)

theorem normalFall (p : target C H A b) (k : Shorten 6 A C)
    (c : Scheme C) (h : Scheme H) (q : singleField b) : Result C H A b := by
  obtain ⟨d,n⟩ := p
  have z : Red (term C H A b) (term C H C b) := .pi .refl (.pi .refl (.pi k.red .refl))
  have y := Subject.reduction (Subject.sound d) z
  have bad : NoR [C,H,C] b := failBody c h q
  have no : NoR [] (term C H C b) := failClose bad
  have closed : Fall [] (term C H A b) (term C H C b) := by
    refine ⟨d,z,n,no,?_⟩
    intro z t e
    rcases same k n t with h|rfl
    · exact (e h).elim
    · exact no
  have noend : ¬ Final sys [] (term C H C b) star := by
    rintro (r|⟨_,_,r,_,_⟩) <;> exact no r
  obtain ⟨_,gc⟩ := domain d
  obtain ⟨_,u⟩ := codomain d
  obtain ⟨_,u⟩ := codomain u
  obtain ⟨_,ga⟩ := domain u
  obtain ⟨_,gb⟩ := codomain u
  have pc : R sys [H,C] C star := by
    have l := transport gc (σ := Tm.var) (Δ := [H,C]) ⟨valid ga,fun h => by cases h⟩
    rwa [sub_id,sub_id] at l
  cases n with | pi nc n =>
    cases n with | pi nh n =>
      cases n with | pi _ nb =>
        have w := (valid pc).extend pc
        have oldsite := old ga gb
        have newsite := Subject.narrow (.cons .same k.red pc) (Subject.sound oldsite)
        have lose : ∀ {x}, Red (singleUse A b) x → NoR [C,H,C] x := fun g => failUse bad nb w g
        refine ⟨k,closed,y,noend,ga,pc,nc,nh,hidden ga pc nc k gb nb bad,
          hidden ga pc nc k (asrt gb) (.pi .sort (nb.ren _)) (NoR.arr bad w),oldsite,newsite,lose,?_⟩
        rintro (r|⟨_,_,r,_,_⟩) <;> exact lose .refl r

#print axioms normalFall
end FrontierResearch.Hidden120
'''


NORMAL_LAST = r'''open Lean Elab Command
set_option maxHeartbeats 2000000 in
run_cmd liftCoreM do
  let s := mkAppN (mkConst ``Shorten.last) #[mkConst ``@W@,mkConst ``@B@]
  let t := mkAppN (mkConst ``Shorten) #[mkNatLit 1,mkConst ``@X@,mkConst ``@Y@]
  addDecl (.thmDecl {name := `end123, levelParams := [], type := t, value := s})
theorem last123 : Shorten 6 @A@ @C@ := .cons (.cons (.cons (.cons (.cons end123))))
#print axioms last123
set_option maxHeartbeats 2000000 in
run_cmd liftCoreM do
  let args := #[mkConst ``@C@,mkConst ``@A@,mkConst ``@H@,mkConst ``@J@]
  let h := #[mkConst ``ok123,mkConst ``last123,mkConst ``cs123,mkConst ``hs123,mkConst ``bs123]
  let proof := mkAppN (mkConst ``normalFall) (args ++ h)
  let ty := mkAppN (mkConst ``Result) #[args[0]!,args[2]!,args[1]!,args[3]!]
  addDecl (.thmDecl {name := `normal123, levelParams := [], type := ty, value := proof})
#check normal123
#print axioms normal123

open FrontierResearch.Check117 FrontierResearch.ExtraArgument.Fixed
theorem normalClosed123 : ∃ t, NF t ∧ D sys [] t star ∧ ¬ Final sys [] t star :=
  ⟨_,normal123.2.1.2.2.1,normal123.2.2.1,normal123.2.2.2.1⟩
#print axioms normalClosed123
'''


if __name__ == "__main__":
    main()
