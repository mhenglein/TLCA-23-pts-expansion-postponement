"""Concrete C018 loop terms. Only the default operator is the C018 input."""
from pathlib import Path
import runpy

from beta import lift, head_step
from checker import Batch, Decision, check_term, support

S = ('s', 0)
x, y, z, w = (('v', i) for i in range(4))


def app(f, *args):
    for a in args:
        f = '@', f, a
    return f


def lam(a, b):
    return 'lam', a, b


def pi(a, b):
    return 'pi', a, b


def arr(a, b):
    return pi(a, lift(b))


def power(a):
    return arr(a, S)


def frame(t):
    return pi(power(arr(t, t)), app(x, lam(lift(t), x)))


def loop(body=None, index=0, *, result=S):
    """The body sees X at index 0. The requested result type is closed."""
    if type(index) != int or index < 0:
        raise ValueError(index)
    if support(result):
        raise ValueError("the result type must be closed")
    if result != S and body is None:
        raise ValueError("a new result type needs its own operator body")
    body = frame(x) if body is None else body
    u = pi(S, arr(arr(power(power(x)), x), power(power(x))))
    tau = lam(power(power(u)), lam(S, lam(arr(power(power(x)), x),
              lam(power(y), app(w, lam(u, app(y, app(z, app(x, w, z)))))))))

    def sigma(t):
        return app(t, u, tau)

    def shift(t):
        return app(tau, sigma(t))

    def plus(p):
        return lam(u, app(lift(p), shift(x)))

    def step(c):
        return lam(power(u), app(lift(c), plus(x)))

    def ind(p):
        return pi(u, arr(app(sigma(x), lift(p)), app(lift(p), x)))

    def diag(t):
        return pi(power(u), arr(app(sigma(lift(t)), x), app(x, shift(lift(t)))))

    omega = app(tau, lam(power(u), ind(x)))
    delta = lam(u, arr(diag(x), result))

    def call(c, h):
        return app(c, delta, h, step(c))

    c = lam(power(u), lam(ind(x), app(x, omega, plus(x))))
    # h binds three variables between the operator and its parameters.
    operator = lam(result, lift(body, 3, 1))
    h = lam(u, lam(app(sigma(x), delta), lam(diag(y), app(operator, call(x, y)))))
    for _ in range(index):
        c, h = step(c), plus(h)
    return call(c, h)


def self_test():
    probe = Path(__file__).resolve().parents[1] / 'pair-witness' / 'probe.py'
    beta = runpy.run_path(str(probe))['beta']
    batch = Batch(1, [3])
    for i in (0, 1, 2):
        t = loop(index=i)
        check_term(t, 0, 1)
        assert batch.ep((), t, S) == Decision(1, 0, 0)
        for _ in range(6 + 2*i):
            t = head_step(t, beta)
        assert t == frame(loop(index=i+1))
    print("PASS: T0, T1 and T2 have sort 0 and unfold in 6, 8 and 10 head steps")


if __name__ == '__main__':
    self_test()
