"""Generate the targeted Lean stdin tests of #137, §§117–131.

Choose historical, edge, hidden, normal, three or bare. The default checks the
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

from fast import three
from hidden import data as hidden_data, normal_data, split_pi
from paired import (CT, HT, app, check, e, fixed, lift, loose, nfcheck, node,
                    nodes, normal, plug, spine, stages, steps, wh)

# Expected hashes are for traceability, not proof premises.
EXPECTED = {
    "historical": "1b0f95add4a08d514dcc5dada406ec055fcb1ca1a8311ac8cdaa6bfa8aeaaccb",
    "edge": "0e0953d8eb006125179f7cdc4ecf04d16ef6e8bd073ed48a99191f2d0fa1ad36",
    "hidden": "d86bcc80a20656a16bbc9f609c3768e41e5ca8ff8ed7a4559de6faf39e10133c",
    "normal": "9b38d4e368f1796aad8a71b870258d639bbedf1d6d780205b844e3fd8f107dbb",
    "three": "47ba92a71c55221129b25fb3a8b48e2d5e612940e49a87eecd7c8d78bc8356a6",
    "bare": "ba7d02105d19fa1348e98af948ac85b7917e4bedf38aefa7cd5ae0ee79b18d4b",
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
    use_q = mode in ("edge", "three")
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
        if use_q or mode in ("normal", "bare"):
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

    def head_path(t):
        """Certify weak-head reduction to wh(t), without changing operands."""
        if wh(t) == t:
            return terms("hf", [t])
        op, f, arg = nodes[t]
        assert op == "app"
        g = wh(f)
        h = terms("hl", [f, g, arg], head_path(f))
        if nodes[g][0] != "lam":
            return h
        _, annotation, body = nodes[g]
        u, v = app(g, arg), plug(body, arg)
        step = terms("hb", [annotation, body, arg])
        more = terms("ht", [u, v, wh(t)], step, head_path(v))
        return terms("ht", [t, u, wh(t)], h, more)

    def short_proof():
        x, y, a, b, left, right, w, pack, u, aux, ident, base, fresh, plain, _ = three()
        ctx = (base, fresh)

        def site(selector):
            # The last Q rule stops at the fresh head. Its argument types
            # still contain the redexes created by supplying u to the pack.
            f = app(node("var", 0), selector)
            d, t = split_pi(infer(ctx, f))
            assert d == infer(ctx, w)
            instantiated = plug(t, w)
            return row("va", env(ctx), *map(tm, [f, w, d, t, wh(instantiated)]),
                       derive(ctx, f), derive(ctx, w), weak(instantiated), row("hh"))

        _, domain, inner = nodes[pack]
        _, xd, zd = nodes[inner]
        source = terms("fromPack", [domain, xd, zd, u], derive((), pack), derive((), u))
        start = app(left, plain)
        aa, bb = split_pi(wh(start))
        proofs = [source, derive((), y), normalize(x), derive((), a),
                  derive((), left), derive((), right), derive((), w),
                  site(left), site(right), derive((), aux), weak(app(aux, ident)),
                  head_path(start), head_path(plug(bb, w))]
        subjects = [x, y, a, b, left, right, w]
        terms("challenge", subjects)
        terms("resolve", [*subjects, infer((), w), aux, aa, bb], *proofs)
        print("\n".join(rows))
        print('")               `ok127')
        print("#print axioms ok127")

    if mode == "bare":
        c, _, a, z, arg, w, l, r, old, new, m, core = bare_fields()
        assert check((), old) == e and infer((), w) == arg
        decl, _ = split_pi(nodes[new][2])
        use = app(node("var", 0), node("var", 1))
        proofs = [derive((), old), prove_nf(new), derive((), c), derive((c,), decl),
                  *(derive((), x) for x in (arg, z, w, l, r)),
                  derive((a, arg), use), derive((c, arg), use), prove_nf(core),
                  head_path(app(w, node("var", 2), l))]
        subjects = [c, a, arg, z, w, l, r, m, core]
        terms("target", subjects)
        terms("certify", subjects, *proofs)
        print("\n".join(rows))
        print('")               `ok131')
        print("#print axioms ok131")
        return

    if mode == "three":
        return short_proof()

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


def emit_three():
    """Include the raw shape, the assignment bound and the upper-class test."""
    print("import FrontierResearch.Pivotal")
    print("import FrontierResearch.TwinStream")
    print(OBSTRUCTION)
    print("end FrontierResearch.Paired115")
    print(FRESH + Q_RULES)
    print(EDGE_CORE + "end FrontierResearch.Exact119")
    print(THREE_RULES)
    x, y, a, b, l, r, w, *_ = three()
    goal = plug(b, a)
    c, tail = split_pi(goal)
    h, tail = split_pi(tail)
    cy, tail = split_pi(tail)
    domain, body = split_pi(tail)
    op, k, lam = nodes[body]
    assert c == cy and op == "app" and nodes[lam][:2] == ("lam", e)
    kh, args = spine(k)
    assert kh == node("var", 0)
    f, xs = spine(nodes[lam][2])
    assert f == a and len(xs) == 7 and xs[0] == node("var", 2)
    assert nodes[a] == ("lam", c, node("var", 0))
    u, sa = trail(xs[4])
    v, sb = trail(xs[6])
    assert (u, v) == (3, 4)
    print("namespace FrontierResearch.Paired115")
    print("open Tm Fast127")
    syntax = Syntax()
    subjects = list(map(syntax.name, (x, y, a, b, l, r, w)))
    target = syntax.name(goal)
    print(f"theorem sc127 : Scheme {syntax.name(c)} := {syntax.scheme(c)}")
    print(f"theorem sh127 : Scheme {syntax.name(h)} := {syntax.scheme(h)}")
    first = ",".join(map(syntax.name, (c, h, domain)))
    tail = ",".join(map(syntax.name, (k, *xs[1:])))
    stuck = "(.app "*len(args)+".var"+")"*len(args)
    print(f"theorem excl127 : Shape {target} := ⟨{first},(),{tail},rfl,{stuck},"
          f"sc127,sh127,{sa},{sb}⟩")
    print("end FrontierResearch.Paired115")
    print("open FrontierResearch FrontierResearch.Paired115 FrontierResearch.Fast127")
    print(READ_ROWS)
    positives("three")
    print("universe u127")
    print("set_option maxHeartbeats 5000000 in")
    print("theorem three127 {S : Type u127} {P : Spec S} {o : S} (d : P.ax o o) (v : P.rule o o o) :")
    print("    Three P o "+" ".join("(Collapse.paint o "+n+")" for n in subjects[-3:])+" :=")
    print("  allTables "+" ".join(subjects)+" ok127 excl127 d v")
    print("#check three127")
    print("#print axioms three127")


def bare_fields():
    from bare import build

    c, h, a, _, _, z, arg, w, l, r, old, new = build()
    result = wh(app(w, node("var", 2), l))
    m = plug(split_pi(result)[1], e)
    assert result == node("pi", e, lift(m))
    d, inner = split_pi(m)
    b, last = split_pi(inner)
    assert d == c and b == h
    _, core = split_pi(last)
    return c, h, a, z, arg, w, l, r, old, new, m, core


def emit_bare():
    """Hold the closed and open judgments to the very same operand."""
    print("import FrontierResearch.TwinStream")
    print("import FrontierResearch.ExtraArgument.Fixed.Normal")
    print(OBSTRUCTION)
    print("end FrontierResearch.Paired115")
    print(NORMAL_RULES.split("def term (")[0] + BARE_RULES)
    print(NORMAL_OPEN + COMMON_ARM.split("theorem arrRed")[0] + BARE_LOSS)
    print("namespace FrontierResearch.Paired115")
    print("open Tm")
    c, h, a, z, arg, w, l, r, _, _, m, core = bare_fields()
    syntax = Syntax()
    params = list(map(syntax.name, [c, a, h, core, arg, z, w, l, r, m]))
    _, body = split_pi(m)
    _, end = split_pi(body)
    k, _ = split_pi(end)
    op, f, b = nodes[core]
    assert op == "app" and nodes[b][:2] == ("lam", e)
    v, xs = spine(nodes[b][2])
    assert v == node("var", 6) and len(xs) == 6
    u, first = trail(xs[3])
    j, second = trail(xs[5])
    assert (u, j) == (2, 3)
    terms = ",".join(map(syntax.name, (f, *xs)))
    print("end FrontierResearch.Paired115")
    print("open FrontierResearch FrontierResearch.Paired115 FrontierResearch.Hidden120")
    print(f"theorem cs131 : Scheme {params[0]} := {syntax.scheme(c)}")
    print(f"theorem hs131 : Scheme {params[2]} := {syntax.scheme(h)}")
    print(f"theorem bs131 : field {params[0]} {params[2]} {params[9]} {params[3]} :="
          f" ⟨⟨{syntax.name(k)},rfl⟩,{terms},rfl,{first},{second}⟩")
    print(READ_ROWS)
    positives("bare")
    tail = BARE_LAST
    for key, name in zip("PZwlrm", params[4:], strict=True):
        tail = tail.replace("@"+key+"@", name)
    last_field(syntax, c, a, h, core, c, tail)


def emit(mode):
    print("import Lean")
    if mode == "bare":
        return emit_bare()
    if mode == "three":
        return emit_three()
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

EDGE_CORE = r'''namespace FrontierResearch.Exact119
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

'''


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
''' + EDGE_CORE + r'''theorem restrict (h : Handles P [] (paint o t) (sort o)) :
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

# §126. Keep the source variable generic until its image is known.
# Only the exceptional tail may change after instantiation.

FRESH = r'''namespace FrontierResearch.Generic126
open Tm Regular
universe u
variable {S : Type u} {P : Spec S} {Γ Δ : List (Tm S)} {i j n k : Nat}
  {A B X Y T U Z m m' a b f t : Tm S} {s e : S} {ρ : Nat → Nat}
  {σ τ φ ψ : Nat → Tm S} {l : List (Tm S)}

inductive View (P : Spec S) : List (Tm S) → Tm S → Tm S → Prop
  | ax {Γ : List (Tm S)} {s t : S} : P.ax s t → View P Γ (sort s) (sort t)
  | var {Γ : List (Tm S)} {i : Nat} {X : Tm S} : Lookup Γ i X → View P Γ (var i) X
  | pi {Γ : List (Tm S)} {A B : Tm S} {s t u : S} :
      View P Γ A (sort s) → View P (A::Γ) B (sort t) → P.rule s t u → View P Γ (pi A B) (sort u)
  | lam {Γ : List (Tm S)} {A b B : Tm S} {s : S} :
      View P (A::Γ) b B → View P Γ (pi A B) (sort s) → View P Γ (lam A b) (pi A B)
  | app {Γ : List (Tm S)} {f a A B : Tm S} :
      View P Γ f (pi A B) → View P Γ a A → View P Γ (app f a) (B.inst a)
  | red {Γ : List (Tm S)} {m U T : Tm S} : View P Γ m U → Red U T → View P Γ m T

def Map (Γ Δ : List (Tm S)) (ρ : Nat → Nat) :=
  ∀ {i T}, Lookup Γ i T → Lookup Δ (ρ i) (T.ren ρ)

theorem Map.up (g : Map Γ Δ ρ) : Map (A::Γ) (A.ren ρ::Δ) (under ρ) := by
  have h (t : Tm S) : (t.ren Nat.succ).ren (under ρ) = (t.ren ρ).ren Nat.succ := by
    rw [ren_ren, ren_ren]; rfl
  intro i t d
  cases d with
  | zero => rw [h]; exact .zero
  | succ u => rw [h]; exact .succ (g u)

theorem View.rename (k : View P Γ m U) (s : Map Γ Δ ρ) : View P Δ (m.ren ρ) (U.ren ρ) := by
  induction k generalizing ρ Δ with
  | ax h => exact .ax h
  | var d => exact .var (s d)
  | pi _ _ r h j => exact .pi (h s) (j s.up) r
  | lam _ _ h j => exact .lam (h s.up) (j s)
  | app _ _ h j => rw [ren_inst]; exact .app (h s) (j s)
  | red _ r h => exact .red (h s) (r.ren _)

theorem view (k : R P Γ m U) : View P Γ m U := by
  induction k with
  | ax h => exact .ax h
  | start => exact .var .zero
  | wk _ _ h _ => exact h.rename (fun d => .succ d)
  | prod _ _ r h j => exact .pi h j r
  | abs _ _ h j => exact .lam h j
  | app _ _ h j => exact .app h j
  | reduce _ _ r h => exact .red h r
  | conv g => cases g

theorem unique (d : Lookup Γ i X) (f : Lookup Γ i Y) : X = Y := by
  induction d generalizing Y with
  | zero => cases f; rfl
  | succ _ ih => cases f with | succ k => rw [ih k]

inductive Cut : (Nat → Tm S) → Nat → Tm S → Nat → Tm S → Tm S → Prop
  | stop {σ : Nat → Tm S} {i} {Y} : Cut σ i Y 0 (var i) Y
  | next {σ : Nat → Tm S} {i} {Y} {n} {A B W} :
      Cut (lift σ) (i+1) (Y.ren Nat.succ) n B W → Cut σ i Y (n+1) (pi A B) (pi (A.sub σ) W)

theorem Cut.red (w : Cut σ i Y n T U) (r : Red (σ i) Y) : Red (T.sub σ) U := by
  induction w with
  | stop => exact r
  | next _ ih => exact .pi .refl (ih (r.ren _))

theorem atVar (p : Red (var i) t) : t = var i := by
  suffices ∀ {m t : Tm S}, Red m t → var i = m → t = var i from this p rfl
  intro m t h
  induction h <;> intro u
  case refl => exact u.symm
  case trans x y => exact y (x u).symm
  all_goals cases u

theorem Cut.down (w : Cut σ i Y n T U) (r : Red T Z) :
    ∃ W, Cut σ i Y n Z W ∧ Red U W := by
  induction w generalizing Z with
  | stop => cases atVar r; exact ⟨_,.stop,.refl⟩
  | @next σ i Y n A B W _ ih =>
    obtain ⟨_,_,rfl,p,q⟩ := r.pi_inv
    obtain ⟨_,c,e⟩ := ih q
    exact ⟨_,.next c,.pi (p.sub σ) e⟩

theorem Cut.subs (w : Cut σ i Y n T U) (p : τ i = var j)
    (d : ∀ k, (τ k).sub φ = (σ k).sub ψ) :
    Cut φ j (Y.sub ψ) n (T.sub τ) (U.sub ψ) := by
  induction w generalizing φ ψ τ j with
  | stop => simp only [sub,p]; exact .stop
  | @next σ i Y n A B W _ ih =>
    have eq : (A.sub σ).sub ψ = (A.sub τ).sub φ := by
      rw [sub_sub,sub_sub,funext d]
    have g := ih (τ := lift τ) (φ := lift φ) (ψ := lift ψ) (j := j+1)
      (by simp only [lift,p]; rfl) (by
        intro k; cases k with
        | zero => rfl
        | succ l => simp only [lift,sub_ren_succ,d])
    rw [sub_ren_succ] at g
    simp only [sub,eq]
    exact .next g

theorem Cut.pop (w : Cut (lift σ) (i+1) (Y.ren Nat.succ) n B U) (a : Tm S) :
    Cut σ i Y n (B.inst a) (U.inst (a.sub σ)) := by
  have h := w.subs (τ := single a) (φ := σ) (ψ := single (a.sub σ)) (j := i) rfl (by
    intro k; cases k with
    | zero => rfl
    | succ l => exact (inst_ren_succ _ _).symm)
  rw [← Tm.inst,inst_ren_succ] at h
  exact h

def many (m : Tm S) : List (Tm S) → Tm S
  | [] => m
  | a::xs => many (app m a) xs

theorem manyRed (p : Red m t) (args : List (Tm S)) : Red (many m args) (many t args) := by
  induction args generalizing m t with
  | nil => exact p
  | cons _ _ ih => exact ih (.app p .refl)

def Returns (j n : Nat) (m : Tm S) : Prop :=
  ∀ (τ : Nat → Tm S) (args : List (Tm S)), args.length = n → Red (many (m.sub τ) args) (τ j)

theorem Returns.start (j : Nat) : Returns j 0 (var j : Tm S) := by
  intro τ args eq
  cases args with
  | nil => exact .refl
  | cons => cases eq

theorem Returns.app (h : Returns j (n+1) f) : Returns j n (Tm.app f a) :=
  fun τ xs d => h τ (a.sub τ :: xs) (by simp [d])

theorem Returns.lam (h : Returns (j+1) n b) : Returns j (n+1) (Tm.lam A b) := by
  intro τ args d
  cases args with
  | nil => cases d
  | cons v l =>
    have p : l.length = n := Nat.succ.inj d
    have q := h (fun i => (lift τ i).inst v) l p
    rw [show (lift τ (j+1)).inst v = τ j from inst_ren_succ _ _] at q
    change Red (many (Tm.app (Tm.lam (A.sub τ) (b.sub (lift τ))) v) l) (τ j)
    refine .trans (manyRed .beta _) ?_
    rw [inst,sub_sub]
    exact q

theorem Returns.zero (h : Returns j 0 b) : Red b (var j) := by
  have w := h Tm.var [] rfl
  rwa [sub_id] at w

structure Supply (P : Spec S) (e : S) (Γ Δ : List (Tm S)) (σ : Nat → Tm S)
    (i j : Nat) (Y : Tm S) : Prop where
  valid : Valid P .only Δ
  decl : Lookup Γ i (sort e)
  sortY : R P Δ Y (sort e)
  chosen : R P Δ (σ j) Y
  reduce : Red (σ i) Y
  other : ∀ {l A}, Lookup Γ l A → R P Δ (σ l) (A.sub σ) ∨ l = j ∧ A = var i

theorem Supply.up (h : Supply P e Γ Δ σ i j Y) (a : R P Δ (A.sub σ) (sort s)) :
    Supply P e (A::Γ) (A.sub σ::Δ) (lift σ) (i+1) (j+1) (Y.ren Nat.succ) where
  valid := h.valid.extend a
  decl := .succ h.decl
  sortY := .wk h.sortY a
  chosen := .wk h.chosen a
  reduce := h.reduce.ren _
  other := by
    intro l W u
    cases u with
    | zero => rw [sub_ren_succ]; exact .inl (.start a)
    | succ v =>
      rcases h.other v with z|⟨rfl,rfl⟩
      · rw [sub_ren_succ]; exact .inl (.wk z a)
      · exact .inr ⟨rfl,rfl⟩

def Ans (P : Spec S) (Δ : List (Tm S)) (σ : Nat → Tm S)
    (i j : Nat) (Y m T : Tm S) : Prop :=
  R P Δ (m.sub σ) (T.sub σ) ∨
    ∃ n W, Cut σ i Y n T W ∧ Returns j n m ∧ R P Δ (m.sub σ) W

theorem Ans.sorting (h : Ans P Δ σ i j Y m (sort s)) : R P Δ (m.sub σ) (sort s) := by
  rcases h with g|⟨_,_,k,_⟩
  · exact g
  · cases k

theorem Ans.weak (h : Ans P Δ σ i j Y m T) (p : Red (σ i) Y) :
    ∃ W, R P Δ (m.sub σ) W ∧ Red (T.sub σ) W := by
  rcases h with g|⟨_,_,k,_,a⟩
  · exact ⟨_,g,.refl⟩
  · exact ⟨_,a,k.red p⟩

def Both (P : Spec S) (Δ : List (Tm S)) (σ : Nat → Tm S)
    (i j : Nat) (Y m T : Tm S) : Prop :=
  Ans P Δ σ i j Y m T ∧ ∀ {n W}, Cut σ i Y n m W → R P Δ W (T.sub σ)

theorem pass (supply : Supply P e Γ Δ σ i j Y) (g : View P Γ m T) :
    Both P Δ σ i j Y m T := by
  induction g generalizing Δ σ i j Y with
  | ax h =>
    exact ⟨.inl (supply.valid.sorts h),by intro _ _ r; cases r⟩
  | var l =>
    constructor
    · rcases supply.other l with v|⟨rfl,rfl⟩
      · exact .inl v
      · exact .inr ⟨0,Y,.stop,Returns.start _,supply.chosen⟩
    · intro n W r
      cases r with
      | stop =>
        rw [unique l supply.decl]
        exact supply.sortY
  | red _ d ih =>
    obtain ⟨q,r⟩ := ih supply
    refine ⟨?_,fun c => .reduce rfl (r c) (d.sub _)⟩
    rcases q with v|⟨n,W,h,p,g⟩
    · exact .inl (.reduce rfl v (d.sub _))
    · obtain ⟨Z,u,w⟩ := h.down d
      exact .inr ⟨n,Z,u,p,.reduce rfl g w⟩
  | pi _ _ rule ih jh =>
    have v := (ih supply).1.sorting
    obtain ⟨q,r⟩ := jh (supply.up v)
    refine ⟨.inl (.prod v q.sorting rule),?_⟩
    intro n W h
    cases h with
    | next u => exact .prod v (r u) rule
  | lam _ _ ih jh =>
    obtain ⟨q,r⟩ := jh supply
    obtain ⟨_,a⟩ := domain q.sorting
    refine ⟨?_,by intro _ _ u; cases u⟩
    rcases (ih (supply.up a)).1 with v|⟨n,W,h,p,g⟩
    · exact .inl (.abs v q.sorting)
    · exact .inr ⟨n+1,_,.next h,p.lam,.abs g (r (.next h))⟩
  | @app _ f a A B _ _ ih jh =>
    obtain ⟨W,v,w⟩ := (jh supply).1.weak supply.reduce
    refine ⟨?_,by intro _ _ u; cases u⟩
    rcases (ih supply).1 with z|⟨n,Z,h,p,g⟩
    · left
      rw [sub_inst]
      exact .app (.reduce rfl z (.pi w .refl)) v
    · cases h with
      | next u =>
        exact .inr ⟨_,_,u.pop a,p.app,.app (.reduce rfl g (.pi w .refl)) v⟩

def feed (X a : Tm S) : Nat → Tm S
  | 0 => a
  | 1 => X
  | i+2 => var i

theorem hit (x : R P Γ X (sort e)) (y : R P Γ Y (sort e))
    (r : Red X Y) (v : R P Γ a Y) :
    Supply P e (var 0 :: sort e :: Γ) Γ (feed X a) 1 0 Y where
  valid := valid x
  decl := .succ .zero
  sortY := y
  chosen := v
  reduce := r
  other := by
    intro l Z g
    cases g with
    | zero => exact .inr ⟨rfl,rfl⟩
    | succ u =>
      left
      cases u with
      | zero => exact x
      | succ l =>
        rw [sub_ren, sub_ren]
        change R _ _ _ (Tm.sub var _)
        rw [sub_id]
        exact (valid x).vars l

theorem exactAtFresh (x : R P Γ X (sort e)) (y : R P Γ Y (sort e))
    (r : Red X Y) (v : R P Γ a Y)
    (d : R P (var 0 :: sort e :: Γ) t (var 1)) (z : ¬ Red t (var 0)) :
    R P Γ (t.sub (feed X a)) X := by
  rcases (pass (hit x y r v) (view d)).1 with w|⟨n,W,h,p,_⟩
  · exact w
  · cases h with
    | stop => exact (z p.zero).elim
#print axioms exactAtFresh

end FrontierResearch.Generic126
'''

# §127. The application of a closed identity to a marked variable
# still forces the projected type, also before contracting.

THREE_RULES = r'''namespace FrontierResearch.Fast127
open Tm Regular Root Spines Alternating Collapse Check117 Paired115 Exact119
universe u
variable {S : Type u} {P : Spec S} {o : S} {Γ Δ Ξ : List (Tm S)}
  {m M T A B X Y Z a b c d t f l r w p q k C H : Tm S} {s : S}
  {args : List (Tm S)} {ρ : Nat → Nat} {σ τ : Nat → Tm S} {i j : Nat}
theorem snoc (g : Get X args (pi A B)) (z : Red a b) (h : Red (B.inst b) T) :
    Get X (args ++ [a]) T := by
  generalize e : pi A B = U at g
  induction g with
  | nil v =>
    cases e
    exact .cons v (.nil ((arg B z).trans h))
  | cons v _ ih =>
    exact .cons v (ih e)

def Reach (P : Spec S) (Γ : List (Tm S)) (t : Tm S) (args : List (Tm S)) :=
  Stuck t ∧ ∀ {u T}, Red t u → R P Γ u T → ∃ X, Scheme X ∧ Get X args T

theorem Reach.step (k : Reach P Γ t args) (a : Tm S) :
    Reach P Γ (app t a) (args ++ [a]) := by
  constructor
  · intro A b r
    obtain ⟨_,_,p,_,h|⟨_,_,rfl,_⟩⟩ := fromApp r
    · cases h
    · exact k.1 p
  intro m T e v
  obtain ⟨_,_,p,q,rfl|⟨_,_,rfl,_⟩⟩ := fromApp e
  · obtain ⟨_,_,d,_,g⟩ := Pair.appInv v
    obtain ⟨_,s,j⟩ := k.2 p d
    exact ⟨_,s,snoc j q g⟩
  · exact (k.1 p).elim

theorem headCases (v : Red (app (lam C (var 0)) (var i)) m) :
    m = var i ∨ ∃ D, Red C D ∧ m = app (lam D (var 0)) (var i) := by
  obtain ⟨_,_,u,q,r⟩ := fromApp v
  obtain ⟨_,_,rfl,g,k⟩ := fromLam u
  cases Generic126.atVar q
  cases Generic126.atVar k
  rcases r with h|⟨_,_,h,w⟩
  · exact .inr ⟨_,g,h⟩
  · cases h
    exact .inl (Generic126.atVar (i := i) w)

theorem startRun (k : ok Γ i) (c : Scheme C) :
    Reach P Γ (app (lam C (var 0)) (var i)) [] := by
  constructor
  · intro A b r
    rcases headCases r with e|⟨_,_,e⟩ <;> cases e
  intro m T t d
  rcases headCases t with rfl|⟨D,p,rfl⟩
  · obtain ⟨_,_,w,s,v⟩ := k
    exact ⟨_,s,.nil (v.trans (Pair.varInv d w))⟩
  obtain ⟨_,_,h,_,q⟩ := Pair.appInv d
  obtain ⟨_,_,u,j,_⟩ := Repair.generation h
  obtain ⟨_,_,v,_,z⟩ := u.pi_inv
  cases v
  have o := ((Pair.varInv j .zero).trans z).sub (single (var i))
  rw [← inst,inst_ren_succ] at o
  exact ⟨_,c,.nil (p.trans (o.trans q))⟩

def NoType (P : Spec S) (t : Tm S) : Prop := ∀ {Γ u T}, Red t u → ¬ R P Γ u T

inductive SpineVar : Tm S → Prop
  | var {i : Nat} : SpineVar (var i)
  | app {f a : Tm S} : SpineVar f → SpineVar (app f a)

theorem SpineVar.stuck (h : SpineVar f) : Stuck f := by
  induction h with
  | var =>
    intro _ _ v
    cases Generic126.atVar v
  | app _ ih =>
    intro _ _ v
    obtain ⟨_,_,d,_,q|⟨_,_,rfl,_⟩⟩ := fromApp v
    · cases q
    · exact ih d

def Shape (m : Tm S) := ∃ C H A o k a b c d x y,
  m = pi C (pi H (pi C (pi A (app k (lam (sort o)
    (sixA (app (lam C (var 0)) (var 2)) a b c d x y)))))) ∧ SpineVar k ∧
  Scheme C ∧ Scheme H ∧ Trail 3 d ∧ Trail 4 y

theorem failure (w : Shape m) : NoType P m := by
  obtain ⟨C,H,A,o,k0,a,b,c,d,x,y,rfl,sk,sc,sh,sd,sy⟩ := w
  intro Γ n T q h
  obtain ⟨D,_,rfl,f,u⟩ := q.pi_inv
  obtain ⟨L,_,rfl,g,u⟩ := u.pi_inv
  obtain ⟨V,_,rfl,z,u⟩ := u.pi_inv
  obtain ⟨K,_,rfl,_,u⟩ := u.pi_inv
  obtain ⟨_,_,k1,rho1,k2⟩ := fromApp u
  rcases k2 with rfl | ⟨_,_,rfl,_⟩
  case inr => exact sk.stuck k1
  obtain ⟨_,_,rfl,s,rho2⟩ := fromLam rho1
  cases s.fromSort
  obtain ⟨_,p⟩ := codomain h
  obtain ⟨_,p⟩ := codomain p
  obtain ⟨_,p⟩ := codomain p
  obtain ⟨_,p⟩ := codomain p
  obtain ⟨_,_,_,l,_⟩ := Pair.appInv p
  obtain ⟨_,_,_,t,r⟩ := Repair.generation l
  obtain ⟨_,e⟩ := codomain r
  have i : ok (D::Γ) 0 := ⟨_,_,.zero,sc.ren _,f.ren _⟩
  have j : ok (L::D::Γ) 0 := ⟨_,_,.zero,sh.ren _,g.ren _⟩
  have k : ok (V::L::D::Γ) 0 := ⟨_,_,.zero,sc.ren _,z.ren _⟩
  have a₀ := startRun (P:=P) ((k.wk K).wk (sort o)) sc
  obtain ⟨_,s,g⟩ := ((((((a₀.step a).step b).step c).step d).step x).step y).2 rho2 t
  have v := passSix s ⟨3,((j.wk V).wk K).wk (sort o),sd⟩
    ⟨4,(((i.wk L).wk V).wk K).wk (sort o),sy⟩ g
  exact (evades works (relax e)).no v

'''

# The two selectors and the application with a fresh head.
THREE_RULES += r'''def Closed (m : Tm S) := ∀ σ, m.sub σ = m

theorem Closed.fixed (h : Closed m) (ρ : Nat → Nat) : m.ren ρ = m := by
  rw [ren_as_sub]
  exact h _

theorem raised (h : ∀ {i T}, Lookup Γ i T → σ i = var i) :
    ∀ {i T}, Lookup (A::Γ) i T → lift σ i = var i := by
  intro i T z
  cases z with
  | zero => rfl
  | succ p =>
    simp only [Tm.lift,h p]
    rfl

theorem closed' (d : Generic126.View P Γ m T) (h : ∀ {i t}, Lookup Γ i t → σ i = var i) :
    m.sub σ = m := by
  induction d generalizing σ with
  | ax => rfl
  | var l => exact h l
  | app _ _ u v => simp only [sub,u h,v h]
  | pi _ _ _ u v => simp only [sub,u h,v (raised h)]
  | lam _ _ u v => simp only [sub,(pi.inj (v h)).1,u (raised h)]
  | red _ _ u => exact u h

theorem closed (d : R P [] t T) : Closed t :=
  fun _ => closed' (Generic126.view d) (by intro _ _ h; cases h)

theorem into (h : R P [] t T) (v : Valid P .only Γ) : R P Γ t T := by
  have g := transport h (σ:=var) (Δ:=Γ) ⟨v,by intro _ _ l; cases l⟩
  rwa [sub_id,sub_id] at g

def arr (A B : Tm S) := pi A (B.ren Nat.succ)
def one (o : S) (m : Tm S) := arr (sort o) m
def twoD (o : S) (m : Tm S) := arr (one o m) (sort o)
def base (o : S) : Tm S := pi (sort o) (pi (var 0) (pi (pi (var 1) (sort o)) (sort o)))
def pred (o : S) : Tm S := pi (base o) (sort o)
def decl (o : S) (r : Tm S) := pi (pred o) (app (var 0) (r.ren Nat.succ))
def wrap (o : S) (t : Tm S) :=
  lam (sort o) (lam (var 0) (lam (pi (var 1) (sort o)) (app (var 0) (t.ren Nat.succ))))
def query (p : Tm S) := app (app ((p.ren Nat.succ).ren Nat.succ) (var 1)) (var 0)
def site (l w : Tm S) := app (app (var 0) l) w
def ask (o : S) (l w : Tm S) := app (site l w) (sort o)
def inner (o : S) (l w : Tm S) := lam (sort o) ((ask o l w).ren Nat.succ)
def body (o : S) (l r w : Tm S) := app (site r w) (inner o l w)
def whole (o : S) (l r w t : Tm S) := pi (decl o (wrap o t)) (body o l r w)
def closeG (o : S) (l r w : Tm S) := lam (I₀ o) (whole o l r w (query (var 0)))
def use3 (p X a E : Tm S) := app (app (app p X) a) (lam X E)
def need (X a E : Tm S) := (use3 (var 0) X a E).ren Nat.succ

def Neutral (P : Spec S) (o : S) (l w X a E : Tm S) : Prop :=
  R P [decl o (var 0),base o] (site l w) (need X a E)

theorem lifting (σ : Nat → Tm S) :
    (fun k => (lift σ k).ren (under Nat.succ)) = lift (fun k => (σ k).ren Nat.succ) := by
  funext k
  cases k with
  | zero => rfl
  | succ k => simp only [lift,ren_ren]; rfl

theorem arrSub (A t : Tm S) (σ : Nat → Tm S) :
    (arr A t).sub σ = arr (A.sub σ) (t.sub σ) := by
  simp only [arr, sub, sub_ren_succ]

theorem arrRen (A t : Tm S) (ρ : Nat → Nat) :
    (arr A t).ren ρ = arr (A.ren ρ) (t.ren ρ) := by
  simp only [arr,ren,ren_ren]
  rfl

theorem arrR (d : Diag P o) (k : R P Γ A (sort o)) (n : R P Γ B (sort o)) :
    R P Γ (arr A B) (sort o) := .prod k (.wk n k) d.ru

theorem appR (d : R P Γ f (arr A B)) (k : R P Γ a A) : R P Γ (app f a) B := by
  have t := Has.app d k
  rwa [inst_ren_succ] at t

theorem formBase (d : Diag P o) (v : Valid P .only Γ) : R P Γ (base o) (sort o) := by
  have s := v.sorts d.ax
  have t := (v.extend s).extend (.start s)
  have z := t.sorts d.ax
  have y := arrR d (.wk (.start s) (.start s)) z
  exact .prod s (.prod (.start s) (arrR d y z) d.ru) d.ru

theorem wrapR (d : Diag P o) (v : Valid P .only Γ)
    (y : R P (var 0::sort o::Γ) t (var 1)) : R P Γ (wrap o t) (base o) := by
  have b := formBase d v
  have ⟨_,_,_,u,g⟩ := Pair.form b
  obtain ⟨_,_,_,p,_⟩ := Pair.form u
  obtain ⟨_,w⟩ := domain p
  exact .abs (.abs (.abs (.app (.start w) (.wk y w)) p) u) b

theorem declR (d : Diag P o) (h : R P Γ r (base o)) :
    R P Γ (decl o r) (sort o) := by
  have v := valid h
  have t : R P Γ (pred o) (sort o) := arrR d (formBase d v) (v.sorts d.ax)
  exact .prod t (.app (.start t) (.wk h t)) d.ru

theorem useRed (o : S) (t X a b : Tm S) : Red (use3 (wrap o t) X a b)
    (b.inst (t.sub (Generic126.feed X a))) := by
  let r := (t.sub (lift (single X))).inst a
  have w : r = t.sub (Generic126.feed X a) := by
    unfold r inst
    rw [sub_sub]
    have eq : (fun i => (lift (single X) i).sub (single a)) = Generic126.feed X a := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        rw [← inst,lift,inst_ren_succ]
        cases i <;> rfl
    rw [eq]
  rw [← w]
  unfold use3 wrap
  refine .trans (.app (.app .beta .refl) .refl) ?_
  simp only [inst,sub,lift,sub_ren_succ]
  refine .trans (.app .beta .refl) ?_
  simp only [inst,sub,lift,sub_ren_succ]
  refine .trans .beta ?_
  simp only [inst,sub,single]
  rw [← Tm.inst,inst_ren_succ]
  exact .beta

theorem specialize (u : Neutral P o l w X a b) (d : Diag P o)
    (cl : Closed l) (cw : Closed w) (cx : Closed X) (ca : Closed a)
    (x : R P [] X (sort o)) (e : R P [X] b (sort o)) (z : R P Γ (wrap o t) (base o)) :
    R P (decl o (wrap o t)::Γ) (site l w)
      ((b.inst (t.sub (Generic126.feed X a))).ren Nat.succ) := by
  have j := declR d z
  let σ := single (wrap o t)
  have μ : MapTo P .only [base o] Γ σ := by
    refine ⟨valid z,?_⟩
    intro i T h
    cases h with
    | zero => exact z
    | succ s => cases s
  have j' : R P Γ ((decl o (var 0)).sub σ) (sort o) := j
  have k := transport u (extend μ j')
  have v : R P [] (lam X b) (pi X (sort o)) := .abs e (.prod x ((valid e).sorts d.ax) d.ru)
  have c := closed v
  have q : (need X a b).sub (lift σ) = (use3 (wrap o t) X a b).ren Nat.succ := by
    unfold need
    rw [sub_ren_succ]
    unfold use3
    simp only [show (app (app (app (var 0) X) a) (lam X b)).sub σ =
      app (app (app (σ 0) (X.sub σ)) (a.sub σ)) ((lam X b).sub σ) from rfl,c σ,cx σ,ca σ]
    rfl
  rw [q,show (site l w).sub (lift σ) = site l w from by
        simp only [site,sub,lift,cl (lift σ),cw (lift σ)]] at k
  exact .reduce rfl k ((useRed o t X a b).ren _)

structure Data (P : Spec S) (o : S) (X Y a b l r w : Tm S) : Prop where
  xs : R P [] X (sort o)
  ys : R P [] Y (sort o)
  xy : Red X Y
  ac : R P [] a Y
  bs : R P [X] b (sort o)
  cl : Closed l
  cr : Closed r
  cw : Closed w
  left : Neutral P o l w X a (one o b)
  right : Neutral P o r w X a (twoD o b)

theorem fed (b0 : R P [X] b (sort o)) (a0 : R P Γ a X) :
    R P Γ (b.inst a) (sort o) := by
  refine transport b0 (σ:=single a) (Δ:=Γ) ⟨valid a0,?_⟩
  intro i T h
  cases h with
  | zero => rw [← inst,inst_ren_succ]; exact a0
  | succ s => cases s

theorem Data.combine (d : Diag P o) (h : Data P o X Y a b l r w)
    (z : R P Γ (wrap o t) (base o))
    (v : R P Γ (t.sub (Generic126.feed X a)) X) :
    R P Γ (whole o l r w t) (sort o) := by
  let root := t.sub (Generic126.feed X a)
  let Z := b.inst root
  let F := decl o (wrap o t)
  have u := declR d z
  have star0 := (valid h.bs).sorts d.ax
  have p : R P [X] (one o b) (sort o) := arrR d star0 h.bs
  have q : R P [X] (twoD o b) (sort o) := arrR d p star0
  have ha := specialize h.left d h.cl h.cw (closed h.xs) (closed h.ac) h.xs p z
  have hb := specialize h.right d h.cr h.cw (closed h.xs) (closed h.ac) h.xs q z
  simp only [inst,one,twoD,arrSub,arrRen] at ha hb
  have y : R P (F::Γ) (sort o) (sort o) := (valid ha).sorts d.ax
  have k : R P (F::Γ) (ask o l w) (Z.ren Nat.succ) := appR ha y
  have typ : R P (F::Γ) (one o (Z.ren Nat.succ)) (sort o) := arrR d y (.wk (fed h.bs v) u)
  have intro0 : R P (F::Γ) (inner o l w) (one o (Z.ren Nat.succ)) := .abs (.wk k y) typ
  exact .prod u (appR hb intro0) d.ru

theorem Data.before (d : Diag P o) (h : Data P o X Y a b l r w)
    (tp : R P Γ p (I₀ o)) : R P Γ (whole o l r w (query p)) (sort o) := by
  have v := valid tp
  have s := v.sorts d.ax
  have f := Has.start s
  have y : R P (_::_::Γ) (query p) (var 1) := .app (.app (.wk (.wk tp s) f) (.wk f f)) (.start f)
  apply h.combine d (wrapR d v y)
  let F := Generic126.feed X a
  have spin : (query p).sub F = app (app p X) a := by
    simp only [query,sub,sub_ren]
    change app (app (p.sub Tm.var) X) a = _
    rw [sub_id]
  rw [spin]
  have op : R P Γ (app p X) (arr X X) := .app tp (into h.xs v)
  exact appR (.reduce rfl op (.pi h.xy .refl)) (into h.ac v)

'''

# A lower input cannot act as the identity on fresh variables.
THREE_RULES += r'''theorem queryAt (p X a : Tm S) :
    (query p).sub (Generic126.feed X a) = app (app p X) a := by
  simp only [query,sub,sub_ren]
  change app (app (p.sub Tm.var) X) a = _
  rw [sub_id]

theorem extras (v : Valid P .only Γ) : Future P [] Γ id where
  valid := v
  ordinary := by
    intro m T h
    have t : Valid P .ordinary Γ :=
      ⟨fun y => Subject.sound (v.sorts y),fun y => Subject.sound (v.vars y)⟩
    have g := transport h (σ:=var) (Δ:=Γ) ⟨t,by intro _ _ u; cases u⟩
    rw [renId,renId]
    rwa [sub_id,sub_id] at g
  only := by intro m T h; rw [renId,renId]; exact into h v

theorem enter (v : Valid P .only Γ) (h : high P ⟨[],m,T⟩) : high P ⟨Γ,m,T⟩ := by
  have f := extras v
  obtain ⟨k,⟨s,d⟩,b⟩ := h
  have z := f.ordinary k
  have w := f.ordinary d
  have q := b.move f
  simp only [renId] at z w q
  exact ⟨z,⟨_,w⟩,q⟩

def Barrier (P : Spec S) (o : S) : Prop :=
  ∀ {Γ p}, Valid P .only Γ → Safe P (usePool (high P)) Γ p (I₀ o) → ¬Red (query p) (var 0)

theorem blocksCopy (d : Diag P o) {m u : E}
    (f : Q [] m G) (g : Red (app m ii) u) (z : Shape u) : Barrier P o := by
  intro Γ p v h y
  have hm := upper d f gy
  have hi := upper d identQ iy
  let n := paint o m
  have hp := into (gt d) v
  have pr : D P Γ (pi (G₀ o) ((G₀ o).ren Nat.succ)) (sort o) :=
    .prod (Subject.sound hp) (.wk (Subject.sound hp) (Subject.sound hp)) d.ru
  have q : Spine P (usePool (high P)) Γ (I₀ o) [G₀ o,n,i₀ o] (sort o) := by
    refine .cons (.red .refl) (Subject.sound (into (it d) v)) (Subject.sound hp)
       (enter v (included P (ge d))) ?_
    refine .cons (.red .refl) pr (enter v hm).1 (enter v hm) ?_
    change Spine P _ Γ (((G₀ o).ren Nat.succ).inst n) _ _
    rw [inst_ren_succ]
    exact .cons (.red .refl) (Subject.sound hp) (enter v hi).1 (enter v hi) (.nil (.red .refl))
  have x := y.sub (Generic126.feed (G₀ o) n)
  rw [queryAt] at x
  have k : Red (feed p [G₀ o,n,i₀ o]) (paint o u) := .trans (.app x .refl) (reduces o g)
  obtain ⟨_,_,r,_,proof⟩ := h.here v q k
  have s := reduces () r
  change Red (erase (paint o u)) _ at s
  rw [erasePut] at s
  exact failure z s (typing proof)

theorem highVar (g : R P Γ (var i) T) (d : R P Γ T (sort s)) :
    high P ⟨Γ,var i,T⟩ :=
  included P (close P ⟨Subject.sound g,⟨_,Subject.sound d⟩,varSafe g⟩)

theorem twoFresh (d : Diag P o) (v : Valid P .only Γ)
    (h : Safe P (usePool (high P)) Γ p (I₀ o)) :
    Handles P (var 0::sort o::Γ) (query p) (var 1) := by
  have s := v.sorts d.ax
  have a := Has.start s
  have f : Future P Γ (sort o::Γ) Nat.succ :=
    ⟨v.extend s,fun z => .wk z (Subject.sound s),fun z => .wk z s⟩
  have w : Future P (sort o::Γ) (var 0::sort o::Γ) Nat.succ :=
    ⟨f.valid.extend a,fun z => .wk z (Subject.sound a),fun z => .wk z a⟩
  have x := Has.wk a a
  have y := Has.start a
  have j := highVar x (w.valid.sorts d.ax)
  have k := highVar y x
  have r : R P _ (pi (var 1) (var 2)) (sort o) := arrR d x x
  have z := (h.move f).move w
  intro b e
  exact z.here w.valid (args:=[var 1,var 0]) (U := var 1) (.cons (.red .refl)
    (Subject.sound (into (it d) w.valid)) (Subject.sound x) j
    (.cons (.red .refl) (Subject.sound r) (Subject.sound y) k (.nil (.red .refl)))) e

'''

# Account for every reduction of the request, including under binders.
THREE_RULES += r'''theorem pull (r : Red (b.ren ρ) m) : ∃ y, Red b y ∧ m = y.ren ρ := by
  refine r.preserve (Q := fun x => ∃ y, Red b y ∧ x = y.ren ρ) ?_ ⟨_,.refl,rfl⟩
  rintro _ _ ⟨y,q,rfl⟩ p
  obtain ⟨_,k,d⟩ := Subject.pull y _ p
  exact ⟨_,q.trans k.red,d⟩

theorem rigRen (v : Rigid m) (ρ : Nat → Nat) : Rigid (m.ren ρ) := by
  intro _ r
  obtain ⟨_,p,rfl⟩ := pull r
  rw [v p]

theorem rigSort (o : S) : Rigid (sort o) := fun q => q.fromSort

theorem rigProd (a : Rigid A) (b : Rigid B) : Rigid (pi A B) := by
  intro _ q
  obtain ⟨_,_,rfl,r,t⟩ := q.pi_inv
  rw [a r,b t]

theorem rigLam (a : Rigid A) (b : Rigid B) : Rigid (lam A B) := by
  intro _ q
  obtain ⟨_,_,rfl,r,t⟩ := fromLam q
  rw [a r,b t]

def Fixed (m : Tm S) : Prop := Rigid m ∧ Stuck m

theorem fv (i : Nat) : Fixed (var i : Tm S) :=
  ⟨Rigid.var,fun k => by cases Rigid.var k⟩

theorem Fixed.arg (m : Fixed f) (n : Rigid a) : Fixed (app f a) := by
  have v : Rigid (app f a) := by
    intro _ u
    obtain ⟨_,_,h,k,q|⟨_,_,rfl,_⟩⟩ := fromApp u
    · rw [q,m.1 h,n k]
    · exact (m.2 h).elim
  exact ⟨v,fun k => by cases v k⟩

theorem rigBody (o : S) (cl : Rigid l) (cr : Rigid r) (cw : Rigid w) : Rigid (body o l r w) := by
  have b := (((fv 0).arg cl).arg cw).arg (rigSort o)
  intro z v
  exact ((((fv 0).arg cr).arg cw).arg (rigLam (rigSort o) (rigRen b.1 Nat.succ))).1 v

theorem rigPred (o : S) : Rigid (pred o) :=
  rigProd (rigProd (rigSort o) (rigProd Rigid.var (rigProd
    (rigProd Rigid.var (rigSort o)) (rigSort o)))) (rigSort o)

theorem wholeInv (d : Rigid (body o l r w)) (u : Red (whole o l r w t) m) :
    ∃ b, Red t b ∧ m = whole o l r w b := by
  obtain ⟨_,_,rfl,q,k⟩ := u.pi_inv
  rw [d k]
  obtain ⟨_,_,rfl,v,n⟩ := q.pi_inv
  rw [rigPred o v]
  obtain ⟨_,rfl,z₁⟩ := appvar n
  obtain ⟨_,g₁,rfl⟩ := pull z₁
  obtain ⟨_,_,rfl,v₁,w₁⟩ := fromLam g₁
  obtain ⟨_,_,rfl,v₂,w₂⟩ := fromLam w₁
  obtain ⟨_,_,rfl,v₃,w₃⟩ := fromLam w₂
  rw [v₁.fromSort,Rigid.var v₂,rigProd Rigid.var (rigSort o) v₃]
  obtain ⟨_,rfl,z₂⟩ := appvar w₃
  obtain ⟨_,g₂,rfl⟩ := pull z₂
  exact ⟨_,g₂,rfl⟩

theorem wholeRed (o : S) (l r w : Tm S) (u : Red t b) : Red (whole o l r w t) (whole o l r w b) :=
  .pi (.pi .refl (.app .refl ((Red.lam .refl (.lam .refl (.lam .refl
    (.app .refl (u.ren Nat.succ))))).ren Nat.succ))) .refl

theorem stable (d : Rigid (body o l r w)) (h : Rigid t) : Rigid (whole o l r w t) := by
  intro _ u
  obtain ⟨_,p,rfl⟩ := wholeInv d u
  rw [h p]

theorem stableG (d : Rigid (body o l r w)) : Rigid (closeG o l r w) :=
  rigLam (rigidQ iy o).1 (stable d (((fv 2).arg Rigid.var).arg Rigid.var).1)

theorem applyG (cl : Closed l) (cr : Closed r) (cw : Closed w) (o : S) (p : Tm S) :
    Red (app (closeG o l r w) p) (whole o l r w (query p)) := by
  refine .trans .beta ?_
  have h : (body o l r w).sub (lift (single p)) = body o l r w := by
    simp only [body,inner,ask,site,sub,sub_ren_succ,cl _,cr _,cw _]
    rfl
  have k : (decl o (wrap o (query (var 0)))).sub (single p) = decl o (wrap o (query p)) := by
    simp only [decl,wrap,query,sub,sub_ren_succ]
    rfl
  rw [inst]
  change Red (pi ((decl o (wrap o (query (var 0)))).sub (single p))
    ((body o l r w).sub (lift (single p)))) _
  rw [k,h]
  exact .refl

theorem Data.start (d : Diag P o) (h : Data P o X Y a b l r w) :
    R P [] (closeG o l r w) (G₀ o) :=
  .abs (h.before d (.start (it d))) (gt d)

theorem Data.serve (d : Diag P o) (h : Data P o X Y a b l r w)
    (z : Barrier P o) (g : Rigid (body o l r w))
    (v : Valid P .only Γ) (u : Safe P (usePool (high P)) Γ p (I₀ o)) :
    Handles P Γ (app (closeG o l r w) p) (sort o) := by
  intro n j
  refine expandH ?_ (applyG h.cl h.cr h.cw o p) j
  intro Z f
  obtain ⟨t,s,rfl⟩ := wholeInv g f
  obtain ⟨t',_,y,q,k⟩ := twoFresh d v u s
  cases Generic126.atVar q
  have n : ¬ Red t' (var 0) := fun a => z v u (s.trans (y.trans a))
  have m := Generic126.exactAtFresh (into h.xs v) (into h.ys v) h.xy (into h.ac v) k n
  exact ⟨_,_,wholeRed _ _ _ _ y,.refl,h.combine d (wrapR d v k) m⟩

theorem Data.high (d : Diag P o) (h : Data P o X Y a b l r w)
    (z : Barrier P o) (f : Rigid (body o l r w)) :
    Alternating.high P ⟨[],closeG o l r w,G₀ o⟩ := by
  have t := h.start d
  refine ⟨Subject.sound t,⟨_, Subject.sound (gt d)⟩,?_⟩
  intro Δ ρ v args U path
  rw [(closed t).fixed]
  rw [(closed (gt d)).fixed] at path
  cases path with
  | nil c => exact changeH (singleH (stableG f) (into t v.valid)) c
  | @cons _ p A B W ls s c _ _ j tail =>
    obtain ⟨dx,dy⟩ := components (A:=I₀ o) (B:=sort o) c
    have x := (openLow P j).2.2.change dx.symm
    intro Z a
    exact stest (m:=app (closeG o l r w) p) (o:=o) (K:=low P)
      (h.serve d z f v.valid x) (tail.change (convSub dy (single p))) a
#print axioms Data.high

'''

# Both product exposures are required on the last step.
THREE_RULES += r'''open TwinStream (Head)

def Bound (o : S) (l w M : Tm S) := ∃ A B,
  Head (app l (wrap o (var 0))) (pi A B) ∧ Head (B.inst w) (one o M)

theorem bound (e : Bound o l w M) (h : R P (decl o (wrap o (var 0))::Γ) (ask o l w) T) :
    Red M T := by
  obtain ⟨A,B,v,z⟩ := e
  obtain ⟨_,_,g,_,t⟩ := Pair.appInv h
  obtain ⟨_,_,f,_,r⟩ := Pair.appInv g
  obtain ⟨_,_,h,_,q⟩ := Pair.appInv f
  have u : Lookup (decl o (wrap o (var 0))::Γ) 0 (decl o (wrap o (var 0))) :=
    .zero
  obtain ⟨_,_,eq,_,w1⟩ := (Pair.varInv h u).pi_inv
  cases eq
  have f1 := v.factor ((w1.sub (single l)).trans q)
  obtain ⟨_,_,eq,_,w2⟩ := f1.pi_inv
  cases eq
  have f2 := z.factor ((w2.sub (single w)).trans r)
  obtain ⟨_,_,eq,_,w3⟩ := f2.pi_inv
  cases eq
  have k := w3.sub (single (sort o))
  rw [← inst,inst_ren_succ] at k
  exact k.trans t

theorem endBad (d : Diag P o) (g : Bound o l w M) (z : NoType P M)
    (h : R P Γ (whole o l r w (var 0)) T) : False := by
  obtain ⟨_,q⟩ := codomain h
  obtain ⟨_,_,_,j,_⟩ := Pair.appInv q
  obtain ⟨_,_,_,v,t⟩ := Repair.generation j
  obtain ⟨_,u⟩ := codomain t
  have e := (valid q).sorts d.ax
  have t := instantiate v e
  rw [inst_ren_succ] at t
  exact z (bound g t) (instantiate u e)

theorem endLost (d : Diag P o) (g : Bound o l w M) (z : Shape M)
    (f : Rigid (body o l r w)) : NoType P (whole o l r w (var 0)) := by
  intro _ _ _ q h
  cases stable f Rigid.var q
  exact endBad d g (failure z) h

def mid : Tm S := app (lam (var 1) (var 0)) (var 0)

theorem Data.middle (d : Diag P o) (h : Data P o X Y a b l r w) :
    R P [] (whole o l r w mid) (sort o) := by
  have k : R P [] (sort o) (sort o) := .ax d.ax
  have u := Has.start k
  have y := Has.start u
  have s : R P _ mid (var 1) := appR (.abs (.start (.wk u u)) (arrR d (.wk u u) (.wk u u))) y
  have v : R P [] (lam X (var 0)) (arr X X) := .abs (.start h.xs) (arrR d h.xs h.xs)
  exact h.combine d (wrapR d (init P) s)
    (appR (.reduce rfl v (.pi h.xy .refl)) h.ac)

def Three (P : Spec S) (o : S) (l r w : Tm S) :=
  let g := closeG o l r w
  let h := whole o l r w (query (i₀ o))
  let j := whole o l r w mid
  let n := whole o l r w (var 0)
  Rigid g ∧ R P [] g (G₀ o) ∧ high P ⟨[],g,G₀ o⟩ ∧
  R P [] (app g (i₀ o)) (sort o) ∧ Red (app g (i₀ o)) h ∧
  R P [] h (sort o) ∧ Red h j ∧ R P [] j (sort o) ∧ Red j n ∧
  Rigid n ∧ D P [] n (sort o) ∧ NoType P n ∧ ¬Final P [] n (sort o) ∧
  ¬Handles P [] (app g (i₀ o)) (sort o) ∧ Pivotal.Edge P (self o) (self o)

theorem collect (d : Diag P o) (h : Data P o X Y a b l r w) (z : Barrier P o)
    (f : Rigid (body o l r w)) (lost : NoType P (whole o l r w (var 0))) :
    Three P o l r w := by
  have g := h.start d
  have positive : R P [] (app (closeG o l r w) (i₀ o)) (sort o) := .app g (ip d)
  have p := applyG h.cl h.cr h.cw o (i₀ o)
  have q := wholeRed o l r w (t:=query (i₀ o)) (b:=mid) (.app .beta .refl)
  have t := wholeRed o l r w (t:=mid) (b:=var 0) .beta
  have u := (p.trans q).trans t
  have no : ¬Handles P [] (app (closeG o l r w) (i₀ o)) (sort o) := by
    intro a
    obtain ⟨_,_,v,_,b⟩ := a u
    exact lost v b
  have up := h.high d z f
  refine ⟨stableG f,g,up,positive,p,h.before d (ip d),q,h.middle d,t,stable f Rigid.var,
    Subject.reduction (Subject.sound positive) u,lost,?_,no,opens d up no⟩
  rintro (a|⟨_,_,a,_,_⟩) <;> exact lost .refl a
#print axioms collect

'''

# Keep exactly the same programs when adding ambient sorts.
THREE_RULES += r'''theorem release {m : E} (z : NoType sys m) {o : S} {n : Tm S} (c : n = paint o m) :
    NoType P n := by
  rintro Γ u U w h
  subst n
  have v := reduces () w
  change Red (erase (paint o m)) _ at v
  rw [erasePut] at v
  exact z v (typing h)

theorem painted {l r w : E} (o : S) :
    whole o (paint o l) (paint o r) (paint o w) (var 0) =
      paint o (whole () l r w (var 0)) := by
  simp only [whole,body,site,inner,ask,decl,wrap,pred,base,paint,renames]

theorem fixedUnit {m t : E} (v : Q [] m t) : Rigid m := by
  have k : Rigid (paint () m) := (rigidQ v ()).1
  have u : ∀ t : E, paint () t = t := by
    intro t
    induction t <;> simp only [paint, *] <;> rfl
  rw [u] at k
  exact fun {_} r => k r

theorem promote {l w X a b : E} (d : Diag P o) (x : Neutral sys () l w X a b) :
    Neutral P o (paint o l) (paint o w) (paint o X) (paint o a) (paint o b) := by
  have g := intoSort o d.ax d.ru x
  unfold need at g
  rw [renames] at g
  exact g

theorem pOne {t : E} (o : S) : paint o (one () t) = one o (paint o t) := by
  simp only [one,arr,paint,renames]
theorem pTwo {t : E} (o : S) : paint o (twoD () t) = twoD o (paint o t) := by
  change pi (paint o (one () t)) _ = _
  rw [pOne]
  rfl

structure Pieces (X Y a b l r w : E) : Prop where
  xs : R sys [] X star
  ys : R sys [] Y star
  xy : Red X Y
  ac : R sys [] a Y
  bs : R sys [X] b star
  ql : Q [] l (pred ())
  qr : Q [] r (pred ())
  qw : ∃ T, Q [] w T
  left : Neutral sys () l w X a (one () b)
  right : Neutral sys () r w X a (twoD () b)
  edge : ∃ g, Q [] g G ∧ Red (app g ii) (b.inst a)
  bound : Bound () l w (b.inst a)

theorem Pieces.check {X Y a b l r w : E} (h : Pieces X Y a b l r w)
    (z : Shape (b.inst a)) (d : Diag P o) :
    Three P o (paint o l) (paint o r) (paint o w) := by
  have l1 := promote d h.left
  have l2 := promote d h.right
  rw [pOne] at l1
  rw [pTwo] at l2
  obtain ⟨_,qh⟩ := h.qw
  have data : Data P o (paint o X) (paint o Y) (paint o a) (paint o b)
      (paint o l) (paint o r) (paint o w) :=
    ⟨intoSort o d.ax d.ru h.xs, intoSort o d.ax d.ru h.ys, reduces o h.xy,
     intoSort o d.ax d.ru h.ac, intoSort o d.ax d.ru h.bs,
     closed (intoSort o d.ax d.ru (h.ql.r empty)),closed (intoSort o d.ax d.ru (h.qr.r empty)),
     closed (intoSort o d.ax d.ru (qh.r empty)),l1,l2⟩
  obtain ⟨_,q,red⟩ := h.edge
  have f : Rigid (body () l r w) := rigBody () (fixedUnit h.ql) (fixedUnit h.qr) (fixedUnit qh)
  have no : NoType sys (whole () l r w (var 0)) := endLost ⟨trivial,trivial⟩ h.bound z f
  exact collect d data (blocksCopy d q red z)
    (rigBody o (rigidQ h.ql o).1 (rigidQ h.qr o).1 (rigidQ qh o).1) (release no (painted o))

#print axioms Pieces.check

theorem allTables (X Y a b l r w : E) (h : Pieces X Y a b l r w) (z : Shape (b.inst a)) :
    ∀ {S : Type u} {P : Spec S} {o : S}, P.ax o o → P.rule o o o →
      Three P o (paint o l) (paint o r) (paint o w) :=
    fun d v => h.check z ⟨d,v⟩

end FrontierResearch.Fast127
namespace FrontierResearch.Check117
open Tm Regular Fast127 TwinStream Exact119

theorem fromPack (T D Z u : E) (v : V [] (lam T (lam D Z)) (pi T (pi D star)))
    (p : V [] u T) :
    R sys [] (D.inst u) star ∧ R sys [D.inst u] (Z.sub (lift (single u))) star := by
  have g := p []
  have e : MapTo sys .only [T] [] (single u) := by
    refine ⟨empty,?_⟩
    intro i A h
    cases h with
    | zero =>
      rw [← inst,inst_ren_succ]
      exact g.r empty
    | succ s => cases s
  cases v [] with
  | lam j k =>
    have validT := empty.extend (j.domain.r empty)
    cases k with
    | lam pd term =>
      have xd := pd.domain.r validT
      have d := transport xd e
      exact ⟨d,transport (term.r (validT.extend xd)) (extend e d)⟩

theorem hf (m : E) : Head m m := .nil
theorem hb (A b a : E) : Head (app (lam A b) a) (b.inst a) := .cons .root .nil
theorem hl (f g a : E) (h : Head f g) : Head (app f a) (app g a) := h.left a
theorem ht (m n t : E) (h : Head m n) (i : Head n t) : Head m t := h.trans i

def challenge (X Y a b l r w : E) := Pieces X Y a b l r w

theorem resolve (X Y a b l r w K g A B : E)
    (source : R sys [] X star ∧ R sys [X] b star)
    (ys : V [] Y star) (xy : Red X Y) (ac : V [] a Y)
    (ql : V [] l (Fast127.pred ())) (qr : V [] r (Fast127.pred ())) (qw : V [] w K)
    (left : V [decl () (var 0),base ()] (site l w) (need X a (one () b)))
    (right : V [decl () (var 0),base ()] (site r w) (need X a (twoD () b)))
    (q : V [] g G) (z : Red (app g ii) (b.inst a))
    (v : Head (app l (wrap () (var 0))) (pi A B)) (j : Head (B.inst w) (one () (b.inst a))) :
    challenge X Y a b l r w := by
  have d : Diag sys () := ⟨trivial,trivial⟩
  have c := formBase d empty
  have h := empty.extend c
  have ξ := h.extend (declR d (.start c))
  exact ⟨source.1,(ys []).r empty,xy,(ac []).r empty,source.2,
    ql [],qr [],⟨_,qw []⟩,(left []).r ξ,(right []).r ξ,
    ⟨_,q [],z⟩,⟨_,_,v,j⟩⟩
end FrontierResearch.Check117'''


# §131. One bare operand and a hidden sorting in an entirely normal subject.
BARE_RULES = r'''open TwinStream (Head)

theorem hf (m : E) : Head m m := .nil
theorem hb (A b a : E) : Head (app (lam A b) a) (b.inst a) := .cons .root .nil
theorem hl (f g a : E) (h : Head f g) : Head (app f a) (app g a) := h.left a
theorem ht (m n t : E) (h : Head m n) (i : Head n t) : Head m t := h.trans i

def operand : E := app (var 0) (var 1)
def store (P Z : E) : E := pi P (pi Z (app (app (var 1) (var 2)) (var 0)))
def ask (w l : E) : E := app (app (app (var 1) w) l) star
def expr (P Z w l r : E) : E :=
  pi (store P Z) (app (app (app (var 0) w) r) (lam star (ask w l)))

def target (C A P Z w l r M b : E) :=
  R sys [] (pi A (expr P Z w l r)) star ∧ NF (pi C (expr P Z w l r)) ∧
  R sys [] C star ∧ R sys [C] (store P Z) star ∧
  R sys [] P star ∧ R sys [] Z star ∧ R sys [] w P ∧ R sys [] l Z ∧ R sys [] r Z ∧
  R sys [P,A] operand (pi Z star) ∧ R sys [P,C] operand (pi Z star) ∧
  NF b ∧ Head (app (app w (var 2)) l) (pi star (M.ren Nat.succ))

theorem certify (C A P Z w l r M b : E)
    (p : V [] (pi A (expr P Z w l r)) star) (n : NF (pi C (expr P Z w l r)))
    (x : V [] C star) (j : V [C] (store P Z) star)
    (v : V [] P star) (z : V [] Z star) (u : V [] w P) (s : V [] l Z) (t : V [] r Z)
    (q : V [P,A] operand (pi Z star)) (d : V [P,C] operand (pi Z star))
    (b0 : NF b) (head0 : Head (app (app w (var 2)) l) (pi star (M.ren Nat.succ))) :
    target C A P Z w l r M b := by
  obtain ⟨_,a⟩ := domain (p [] empty)
  have nc := empty.extend (x [] empty)
  have na := empty.extend a
  exact ⟨p [] empty,n,x [] empty,j [] nc,v [] empty,z [] empty,u [] empty,s [] empty,t [] empty,
    q [] (na.extend (v _ na)),d [] (nc.extend (v _ nc)),b0,head0⟩
end FrontierResearch.Check117
'''

BARE_LOSS = r'''open TwinStream (Head)
variable {P Z w l r M : E}

def NoR (g : Env) (m : E) := ∀ {K}, R sys g m K → False

def field (C H M b : E) :=
  (∃ K, M = pi C (pi H (pi K b))) ∧
  ∃ f a x y d u v, b = app f (lam star (sixA (var 6) a x y d u v)) ∧
    Trail 2 d ∧ Trail 3 v

theorem reject (v : ok Γ 2) (c : Scheme C) (h : Scheme H)
    (o : field C H M b) (n : NF b) (p : Red M t) : NoR Γ t := by
  obtain ⟨⟨K,rfl⟩,f,a,x,y,d,u,z,rfl,sd,sz⟩ := o
  obtain ⟨D,_,rfl,i,r1⟩ := p.pi_inv
  obtain ⟨L,_,rfl,j,r2⟩ := r1.pi_inv
  obtain ⟨G,_,rfl,_,r3⟩ := r2.pi_inv
  cases n.frozen r3
  intro U k
  obtain ⟨_,k⟩ := codomain k
  obtain ⟨_,k⟩ := codomain k
  obtain ⟨_,k⟩ := codomain k
  obtain ⟨_,_,_,kp,_⟩ := Pair.appInv k
  obtain ⟨_,_,_,t,r⟩ := Repair.generation kp
  obtain ⟨_,e⟩ := codomain r
  have pc : ok (D::Γ) 0 := ⟨_,_,.zero,c.ren _,i.ren _⟩
  have ph : ok (L::D::Γ) 0 := ⟨_,_,.zero,h.ren _,j.ren _⟩
  obtain ⟨_,_,lookup,s,v0⟩ := (((v.wk D).wk L).wk G).wk star
  have run := pathR t (.app (.app (.app (.app (.app (.app .var)))))) lookup
    (.push (.push (.push (.push (.push (.push .done))))))
  have bad := passSix s ⟨2,(ph.wk G).wk star,sd⟩
    ⟨3,((pc.wk L).wk G).wk star,sz⟩ (run.back v0)
  exact (evades works (relax e)).no bad

theorem bound (v : Head (app (app w (var 2)) l) (arr M))
    (p : R sys [star,store P Z,C] (ask w l) T) : Red M T := by
  obtain ⟨_,_,g,_,t⟩ := Pair.appInv p
  obtain ⟨_,_,f,_,r⟩ := Pair.appInv g
  obtain ⟨_,_,h,_,q⟩ := Pair.appInv f
  have u : Lookup [star,store P Z,C] 1 (((store P Z).ren Nat.succ).ren Nat.succ) :=
    .succ .zero
  obtain ⟨_,_,eq,_,w1⟩ := (Pair.varInv h u).pi_inv
  cases eq
  obtain ⟨_,_,eq,_,w2⟩ := ((w1.sub (single w)).trans q).pi_inv
  cases eq
  have a := (w2.sub (single l)).trans r
  change Red (app (app ((w.ren Nat.succ).inst l) (var 2)) l) _ at a
  rw [inst_ren_succ] at a
  obtain ⟨_,_,eq,_,w3⟩ := (v.factor a).pi_inv
  cases eq
  have z := w3.sub (single star)
  rw [← inst,inst_ren_succ] at z
  exact z.trans t

def lost (C A P Z w l r : E) :=
  let m := expr P Z w l r
  Shorten 6 A C ∧ R sys [] (pi A m) star ∧ Red (pi A m) (pi C m) ∧ NF (pi C m) ∧
  R sys [] C star ∧ R sys [C] (store P Z) star ∧
  R sys [] P star ∧ R sys [] Z star ∧ R sys [] w P ∧ R sys [] l Z ∧ R sys [] r Z ∧
  R sys [P,A] operand (pi Z star) ∧ R sys [P,C] operand (pi Z star) ∧
  R sys [A] m star ∧ D sys [C] m star ∧ NoR [C] m ∧ ¬ Final sys [C] m star ∧
  D sys [] (pi C m) star ∧ NoR [] (pi C m) ∧ ¬ Final sys [] (pi C m) star

theorem bare (s : target C A P Z w l r M b) (k : Shorten 6 A C) (c : Scheme C)
    (h : Scheme H) (o : field C H M b) : lost C A P Z w l r := by
  obtain ⟨p,n,x,j,a,z,u,s,t,i,i',n0,g⟩ := s
  have none : NoR [C] (expr P Z w l r) := by
    intro U l0
    obtain ⟨_,e⟩ := codomain l0
    obtain ⟨_,_,_,kp,_⟩ := Pair.appInv e
    obtain ⟨_,_,_,d,q⟩ := Repair.generation kp
    obtain ⟨_,bad⟩ := codomain q
    have cv : ok [C] 0 := ⟨_,_,.zero,c.ren Nat.succ,.refl⟩
    exact reject ((cv.wk (store P Z)).wk star) c h o n0 (bound g d) bad
  have no : NoR [] (pi C (expr P Z w l r)) := by
    intro U d
    obtain ⟨_,f⟩ := codomain d
    exact none f
  have red : Red (pi A (expr P Z w l r)) (pi C (expr P Z w l r)) := .pi k.red .refl
  obtain ⟨_,old⟩ := codomain p
  have prev := Subject.narrow (.cons .same k.red x) (Subject.sound old)
  refine ⟨k,p,red,n,x,j,a,z,u,s,t,i,i',old,prev,none,?_,Subject.reduction (Subject.sound p) red,no,?_⟩
  · rintro (d|⟨_,_,d,_,_⟩) <;> exact none d
  · rintro (d|⟨_,_,d,_,_⟩) <;> exact no d

#print axioms bare
end FrontierResearch.Hidden120
'''

BARE_LAST = r'''open Lean Elab Command
set_option maxHeartbeats 2000000 in
run_cmd liftCoreM do
  let s := mkAppN (mkConst ``Shorten.last) #[mkConst ``@W@,mkConst ``@B@]
  let t := mkAppN (mkConst ``Shorten) #[mkNatLit 1,mkConst ``@X@,mkConst ``@Y@]
  addDecl (.thmDecl {name := `end131, levelParams := [], type := t, value := s})
theorem last131 : Shorten 6 @A@ @C@ := .cons (.cons (.cons (.cons (.cons end131))))
#print axioms last131
set_option maxHeartbeats 2000000 in
run_cmd liftCoreM do
  let args := #[mkConst ``@C@,mkConst ``@A@,mkConst ``@H@,mkConst ``@J@,mkConst ``@P@,
    mkConst ``@Z@,mkConst ``@w@,mkConst ``@l@,mkConst ``@r@,mkConst ``@m@]
  let h := #[mkConst ``ok131,mkConst ``last131,mkConst ``cs131,mkConst ``hs131,mkConst ``bs131]
  let proof := mkAppN (mkConst ``bare) (args ++ h)
  let ty := mkAppN (mkConst ``lost) #[args[0]!,args[1]!,args[4]!,args[5]!,args[6]!,args[7]!,args[8]!]
  addDecl (.thmDecl {name := `bare131, levelParams := [], type := ty, value := proof})
#check bare131
#print axioms bare131
'''


if __name__ == "__main__":
    main()
