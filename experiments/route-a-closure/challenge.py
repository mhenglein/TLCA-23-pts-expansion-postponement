"""Try to falsify the two pruning rules on finite, fully reduced graphs."""
from functools import cache
from pathlib import Path
import runpy

from beta import head, joins, steps, Limit

ref = runpy.run_path(str(Path(__file__).resolve().parents[1] / 'pair-witness' / 'probe.py'))


@cache
def raw(n, depth):
    if n == 1:
        return (('s', 0), *(('v', i) for i in range(depth)))
    return tuple((tag, x, y)
                 for tag in ('pi', 'lam', '@') for k in range(1, n, 2)
                 for x in raw(k, depth)
                 for y in raw(n - 1 - k, depth + (tag != '@')))


def check():
    count = paths = products = pairs = 0
    for n in (1, 3, 5, 7):
        for t in raw(n, 1):
            count += 1
            assert set(steps(t)) == set(ref['steps'](t)), t
            all_t = ref['closure'](t)
            first = head(t)
            assert first in all_t
            for u in all_t:
                paths += 1
                if u[0] == 'pi':
                    products += 1
                    assert first[0] == 'pi' and u in ref['closure'](first), (t, u, first)
                assert joins(t, u), (t, u)
            if first[0] in ('pi', 'lam'):
                flip = ('lam' if first[0] == 'pi' else 'pi', *first[1:])
                assert not joins(t, flip)
    atoms = raw(1, 1) + raw(3, 1) + raw(5, 1)
    closures = [ref['closure'](t) for t in atoms]
    for i, a in enumerate(atoms):
        for j, b in enumerate(atoms[:i + 1]):
            pairs += 1
            assert joins(a, b) == bool(closures[i] & closures[j]), (a, b)
    v, s = ('v', 0), ('s', 0)
    dup = ('lam', s, ('@', v, v))
    loop = ('@', dup, dup)
    exit_term = ('@', ('lam', s, s), loop)
    assert ref['closure'](exit_term) == {exit_term, s} and joins(exit_term, s)
    try:
        joins(loop, s)
    except Limit:
        pass
    else:
        raise AssertionError("divergence mistaken for a decision")
    return dict(terms=count, paths=paths, products=products, pairs=pairs)


if __name__ == '__main__':
    print(check())
