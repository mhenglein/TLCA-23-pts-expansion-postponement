"""Unnormalized paired-return terms from §§113–115 (draft d41ae9e).

lean_syntax() only emits definitions. The caller supplies Ty, e, and the
constructors of Tm. No reduction or conversion is performed in this module.
"""


def app(head, *args):
    for arg in args:
        head = ("app", head, arg)
    return head


def bind(kind, telescope, body):
    for name, domain in reversed(telescope):
        body = (kind, name, domain, body)
    return body


def pi(telescope, body):
    return bind("pi", telescope, body)


def lam(telescope, body):
    return bind("lam", telescope, body)


def arrow(domain, body):
    return pi([(None, domain)], body)


class Definitions:
    """Resolve names in their lexical scope before sharing equal raw terms."""

    def __init__(self):
        self.lines = []
        self.closed = {"e"}
        self.nodes = {}

    def render(self, term, scope):
        if isinstance(term, str):
            if term in self.closed:
                return term
            return f"(var {scope.index(term)})"
        if term[0] == "app":
            tag, f, a = term
            left = self.render(f, scope)
            right = self.render(a, scope)
        else:
            tag, name, domain, body = term
            left = self.render(domain, scope)
            right = self.render(body, (name,) + scope)
        node = (tag, left, right)
        if node not in self.nodes:
            alias = f"pairedNode{len(self.nodes)}"
            self.lines.append(f"def {alias} : Ty := {tag} {left} {right}")
            self.nodes[node] = alias
        return self.nodes[node]

    def define(self, name, term, context=()):
        ref = self.render(term, tuple(reversed(context)))
        self.lines.append(f"def {name} : Ty := {ref}")
        if not context:
            self.closed.add(name)
            return name
        # Keep open terms named until their next insertion site is known.
        return term


def lean_syntax():
    """Return a string of Lean definitions in dependency order."""
    defs = Definitions()
    define = defs.define
    e = "e"

    def point(X, Y):
        return [("x", X), ("z", app(Y, "x"))]

    def pairs(X, Y):
        return [
            ("p", pi(point(X, Y), e)),
            ("q", pi(point(X, Y), arrow(app("p", "x", "z"), e))),
        ]

    def D0(X, Y):
        return pi(pairs(X, Y), e)

    def D1(X, Y, a):
        return pi(pairs(X, Y), arrow(app(a, "p", "q"), e))

    data = D0("X", "Y")
    A = [
        ("X", e),
        ("Y", arrow("X", e)),
        ("f", arrow(data, "X")),
        ("g", pi([("a", data)], arrow(D1("X", "Y", "a"), app("Y", app("f", "a"))))),
    ]
    generic = ("X", "Y", "f", "g")
    U = define("highU", pi(A, data))
    wA = app("w", *generic)
    V = define("highV", lam([("w", U)], pi(A, D1("X", "Y", wA))))
    pair = pairs(U, V)
    define("lowP", pair[0][1])
    define("lowQ", pair[1][1], ("p",))

    def move(m):
        return lam([("w", U), ("s", app(V, "w"))],
                   app(m, app("f", wA), app("g", wA, app("s", *generic))))

    moved = (move("p"), move("q"))
    inner = A + pairs("X", "Y")
    tau = define("pairedTau", lam([("a", D0(U, V))] + inner, app("a", *moved)))
    ups = define("pairedUpsilon",
                 lam([("a", D0(U, V)), ("b", D1(U, V, "a"))] + inner, app("b", *moved)))

    def sigma(t):
        return app(t, U, V, tau, ups)

    dx = define("highX", app(tau, sigma("x")), ("x", "z"))
    dz = define("highZ", app(ups, sigma("x"), sigma("z")), ("x", "z"))

    def plus(m):
        return lam(point(U, V), app(m, dx, dz))

    def shift(m):
        return lam(pair, app(m, plus("p"), plus("q")))

    def inputs(p, q, x, z):
        return [
            ("y", app(sigma("x"), p, q)),
            ("r", app(sigma("z"), p, q, "y")),
            ("c", app(p, x, z)),
            ("w", app(q, x, z, "c")),
        ]

    def jargs(p, q):
        return point(U, V) + inputs(p, q, "x", "z")

    JA = jargs("p", "q")
    J = pi(JA, e)
    J1 = pi(JA, app("h", "x", "z", "y", "r", "c", "w"))
    j = define("pairedJ", lam(pair, J))
    j1 = define("pairedJ1", lam(pair + [("h", J)], J1))
    omega = define("bigO", app(tau, j))
    omega1 = define("bigO1", app(ups, j, j1))

    EA = pair + inputs("p", "q", dx, dz)
    E1 = pi(EA, app("b", "p", "q", "y", "r", "c", "w"))
    delta = define("bigD", lam(point(U, V), pi(EA, e)))
    delta1 = define("bigD1",
                    lam(point(U, V) + [("b", app(delta, "x", "z"))], E1))

    L = pair + [
        ("h", J), ("l", J1),
        ("v", app("p", omega, omega1)),
        ("w", app("q", omega, omega1, "v")),
    ]
    Hargs = jargs(delta, delta1)

    def frame(T, b):
        return pi([("k", arrow(arrow(e, T), e))], app("k", lam([("t", e)], b)))

    c_args = (omega, omega1, plus("h"), plus("l"), "v", "w")
    h_args = (delta, delta1, "y", "r", shift("c"), shift("w"))
    B = define("codC", frame(app("h", *c_args), app("l", *c_args)),
               tuple(name for name, _ in L))
    N = define("codH", frame(app("c", *h_args), app("w", *h_args)),
               tuple(name for name, _ in Hargs))
    C = define("progC", lam(L, B))
    H = define("progH", lam(Hargs, N))
    define("declC", pi(L, B))
    define("declH", pi(Hargs, N))
    define("seedT", app(C, delta, delta1, H, "l", shift(C), shift("d")), ("d", "l"))
    defs.lines.append("def seedClosed : Ty := pi declC (pi declH seedT)")
    # Stable names for the six binder domains in each proof about a row.
    for label, telescope in (("left", L), ("right", Hargs)):
        local = []
        for index, (name, domain) in enumerate(telescope, start=1):
            define(f"{label}Domain{index}", domain, local)
            local.append(name)
    return "\n".join(defs.lines) + "\n"
