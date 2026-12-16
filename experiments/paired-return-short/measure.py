"""Syntax controls. Normalize the lambda, never its assigned type."""

from functools import cache
from pathlib import Path
import re
import sys

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "paired-return-independent"))
from syntax import lean_syntax

nodes = []


@cache
def node(tag, a=None, b=None):
    nodes.append((tag, a, b))
    return len(nodes) - 1


e = node("sort")


def definitions():
    names = {"e": e}

    def read(tokens):
        tag = next(tokens)
        if tag in names:
            return names[tag]
        if tag == "var":
            return node(tag, int(next(tokens)))
        assert tag in ("lam", "pi", "app")
        return node(tag, read(tokens), read(tokens))

    for line in lean_syntax().splitlines():
        name, term = line.split(" := ")
        tokens = iter(re.findall(r"\w+", term))
        names[name.split()[1]] = read(tokens)
        assert next(tokens, None) is None
    return names


@cache
def subst(t, x, depth=0):
    """Remove one binder, or insert one at depth if x is None."""
    tag, a, b = nodes[t]
    if tag == "sort":
        return t
    if tag == "var":
        if a < depth:
            return t
        if x is None:
            return node(tag, a + 1)
        if a > depth:
            return node(tag, a - 1)
        for _ in range(depth):
            x = subst(x, None)
        return x
    return node(tag, subst(a, x, depth), subst(b, x, depth + (tag != "app")))


@cache
def normal(t):
    tag, a, b = nodes[t]
    if b is None:
        return t, 0
    f, i = normal(a)
    u, j = normal(b)
    if tag == "app" and nodes[f][0] == "lam":
        v, k = normal(subst(nodes[f][2], u))
        return v, i + j + 1 + k
    return node(tag, f, u), i + j


def measure(t):
    @cache
    def visit(m):
        tag, a, b = nodes[m]
        if b is None:
            return 1, 0, a + 1 if tag == "var" else 0
        i, j, x = visit(a)
        k, l, y = visit(b)
        beta = tag == "app" and nodes[a][0] == "lam"
        return 1 + i + k, j + l + beta, max(x, y - (tag != "app"))

    size, redexes, width = visit(t)
    assert width == 0
    return size, redexes, visit.cache_info().currsize


def archived(parts):
    """§123 Q(C) from the same eight normal forms, for size comparison only."""
    (c, _), (h, _), *args = parts
    # K = Π L. (e → N) → e, where c = Π L. N.
    tail, domains = c, []
    for _ in range(6):
        tag, domain, tail = nodes[tail]
        assert tag == "pi"
        domains.append(domain)
    k = node("pi", node("pi", e, subst(tail, None)), e)
    for domain in reversed(domains):
        k = node("pi", domain, k)
    # k α (λt:e.v α). Lift α from d,l past v,k and then t.
    call, body = node("var", 0), node("var", 2)
    for arg, _ in args:
        shifted = subst(subst(arg, None), None)
        call = node("app", call, shifted)
        body = node("app", body, subst(shifted, None))
    q = node("app", call, node("lam", e, body))
    for domain in (k, c, h, c):
        q = node("pi", domain, q)
    assert measure(q)[1] == 0
    return q


def main():
    # Check capture avoidance, reduction in annotations and erasure.
    zero, one = node("var", 0), node("var", 1)
    assert subst(node("lam", zero, one), one) == node("lam", one, node("var", 2))
    erase = node("app", node("lam", e, e), e)
    assert normal(node("lam", erase, zero)) == (node("lam", e, zero), 1)
    names = definitions()
    c, h = names["declC"], names["declH"]
    head = names["seedT"]
    args = []
    for _ in range(6):
        tag, head, arg = nodes[head]
        assert tag == "app"
        args.insert(0, arg)
    assert head == names["progC"]
    # Compare contracting C on the arguments and projecting the products of d.
    out, body = c, one
    for arg in args:
        assert nodes[head][0] == "lam" and nodes[out][0] == "pi"
        assert nodes[head][1] == nodes[out][1]
        head = subst(nodes[head][2], arg)
        out = subst(nodes[out][2], arg)
        body = node("app", body, arg)
    assert head == out and nodes[out][0] == "pi"
    product = node("pi", c, node("pi", h, out))
    short = node("lam", c, node("lam", h, body))
    nf, steps = normal(short)
    parts = [normal(x) for x in (c, h, *args)]
    rebuilt = one
    for arg, _ in parts[2:]:
        rebuilt = node("app", rebuilt, arg)
    assert nf == node("lam", parts[0][0], node("lam", parts[1][0], rebuilt))
    assert steps == sum(n for _, n in parts) and measure(nf)[1] == 0
    print("bottom-up contractions in declarations and arguments:", [n for _, n in parts])
    print("                  tree nodes, redex occurrences, distinct subterms")
    for name, term in [("product", product), ("lambda", short), ("normal lambda", nf),
                       ("§123 Q(C)", archived(parts))]:
        print(f"{name:17}", measure(term))


if __name__ == "__main__":
    main()
