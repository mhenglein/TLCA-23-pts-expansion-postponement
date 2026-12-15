"""First agreement on a product path. See notes/route-a-copies.md."""
from itertools import count, product
import json

from audit import Literal, ref
from beta import head_step, inst, lift
from checker import Batch, Decision
from forced import Table, both, labels, single
from loops import app, arr, lam, loop, x, y


def eligible(t, q):
    p = 1 - q
    return (p in t.losses() and q in t.ax[q] and q in t.ru[q, q]
            and bool(t.form(t.ax[q], t.ax[p])))


def word(t, q):
    # Read a one-hole arrow context inside out. Open one sibling label set.
    start = (*single, single[q], False)
    queue = [(start, ())]
    seen = {start}
    for (a, b, c, opened), path in queue:
        if (a, b) == single and c == both and opened:
            return path
        for side, s, reveal in product(labels, repeat=3):
            if opened and reveal:
                continue

            def step(values, sibling=single[s]):
                if side == 0:
                    return t.form(values, sibling)
                return t.form(sibling, values)

            nxt = (step(a), step(b), step(c, both if reveal else single[s]),
                   opened or bool(reveal))
            if nxt not in seen and all(nxt[:3]):
                seen.add(nxt)
                queue.append((nxt, path+((side, s, reveal),)))
    return None


def reference(code, q):
    # Boolean relations for all possible prefixes and suffixes around the cut.
    # Do not assume a length bound or discard intermediate empty rows.
    rules = Literal(2, code).ru
    identity = frozenset((s, s) for s in labels)
    layers = []
    for side, sibling in product(labels, repeat=2):
        normal = frozenset(((i, j)[side], r) for i, j, r in rules
                           if (j, i)[side] == sibling)
        opened = frozenset(((i, j)[side], r) for i, j, r in rules)
        layers.append((normal, opened))

    def compose(a, b):
        return frozenset((i, k) for i, j in a for h, k in b if j == h)

    length = {identity: 0}
    todo = [identity]
    for prev in todo:
        for layer, _ in layers:
            new = compose(prev, layer)
            if new not in length:
                length[new] = length[prev]+1
                todo.append(new)
    return min((length[a]+1+length[b] for a, b, (r, s) in product(todo, todo, layers)
                if compose(compose(a, r), b) == identity and
                (q, 1-q) in compose(compose(a, s), b)), default=None)


def swap(t, bit):
    if t[0] == 's':
        return 's', t[1] ^ bit
    if t[0] == 'v':
        return t
    return t[0], swap(t[1], bit), swap(t[2], bit)


def number(t, ids):
    if len(t) == 2:
        return t
    tag, a, b = t
    if tag == 'pi':
        tag = ('pi', next(ids))
    return tag, number(a, ids), number(b, ids)


def plain(t):
    if len(t) == 2:
        return t
    op, a, b = t
    return ('pi' if isinstance(op, tuple) else op), plain(a), plain(b)


def advance(t, n):
    for _ in range(n):
        u = head_step(t, ref['beta'])
        assert u is not None and u == head_step(t, inst)
        t = u
    return t


def direct(t):
    # Follow the written codomains. Never substitute an argument for a variable.
    pending = 0
    path = []
    while True:
        if t[0] == '@':
            pending += 1
            t = t[1]
        elif t[0] == 'lam' and pending:
            pending -= 1
            t = t[2]
        elif isinstance(t[0], tuple) and pending == 0:
            path.append(t[0][1])
            t = t[2]
        else:
            return tuple(path)

def positions(t, q, n, opened):
    # All first agreements with the original q proof on the written path.
    # Work from X:q inside the last lambda to the outside. Its assignment
    # can end only in q or p, and both products over X can be formed.
    p = 1 - q
    vals = {(q, None)}
    for i in reversed(range(n+1)):
        for k, side, target in ((2*i+2, both if i in opened else {p}, q),
                                (2*i+1, {p}, p)):
            vals = {(r, k if c == target else m)
                    for c, m in vals for j in side for r in t.ru[j, c]}
    return {m for r, m in vals if r == p}


def nest(prefix, tail):
    for tag, domain in reversed(prefix):
        tail = tag, domain, tail
    return tail


def reveal(product_node):
    tag, hidden, tail = product_node
    return tag, advance(hidden, 1), tail


def check_family(q, literal, codes, depth):
    p = 1-q
    s, a, b = ('s', q), ('s', p), ('s', literal)
    ctx = (a,)   # V:p
    hidden = app(lam(a, x), b)
    body = arr(y, arr(hidden, x))  # under X:q, V has index 1

    def w(i):
        return swap(loop(swap(body, q), i), q)

    batch = Batch(2, codes, cap=32, queries=50000)
    mask = (1 << len(codes)) - 1
    yes, no = Decision(mask, 0, 0), Decision(0, mask, 0)
    assert batch.ep(ctx, hidden, a) == yes and batch.ep(ctx, hidden, s) == no
    target = app(lam(s, x), s)
    assert advance(target, 1) == s and batch.ep(ctx, target, s) == yes
    focus = number(w(0), count())
    prefix = []
    ids = None
    previous = None
    for n in range(depth+1):
        assert plain(focus) == lift(w(n), 2*n)
        assert batch.ep(ctx, w(n), s) == yes
        assert not direct(focus)
        before = advance(focus, 5+2*n)
        assert plain(before) == lift(app(lam(s, body), w(n+1)), 2*n)
        outer, inner = before[1][2], before[1][2][2]
        siblings = outer[0][1], inner[0][1]
        if ids is None:
            ids = siblings
        assert ids == siblings and ids[0] != ids[1]
        # Contract only B in this operator copy under the unapplied binder.
        opened = outer[0], outer[1], reveal(inner)
        assert opened[2][1] == b
        switch = app(lam(s, opened), before[2])
        u = nest(prefix, switch)
        assert direct(u) == ids*(n+1)
        m = plain(u)
        assert batch.ep(ctx, m, a) == batch.ep(ctx, m, s) == yes
        assert batch.ep(ctx, m, target) == yes
        for code in codes:
            assert positions(Table(code), q, n, {n}) == {2*n+2}
        if previous is not None:
            # Two paths to the same marked term: open B one frame earlier,
            # or contract the earlier switch and then build the new switch.
            joint = nest(prefix[:-1], reveal(nest(prefix[-1:], switch)))
            first = advance(previous, 1)
            assert first[2][2] == focus
            # 'before' above is obtained from exactly this focus.
            other = nest(prefix[:-2], (first[0], first[1],
                         (first[2][0], first[2][1], switch)))
            assert joint == other
            for code in codes:
                assert positions(Table(code), q, n, {n-1, n}) == {2*n, 2*n+2}
            assert batch.ep(ctx, plain(joint), a) == batch.ep(ctx, plain(joint), s) == yes
        previous = switch
        # Extend the original path instead of the branch on which B opened.
        exposed = advance(before, 1)
        assert exposed[0] == outer[0] and exposed[2][0] == inner[0]
        prefix.extend((part[0], part[1]) for part in (exposed, exposed[2]))
        focus = exposed[2][2]
    return (depth+1)*len(codes)


def search(depth):
    groups = {}
    misses = []
    candidates = 0
    for code in range(4096):
        t = Table(code)
        if not t.losses():
            continue
        for q in labels:
            if not eligible(t, q):
                continue
            candidates += 1
            w = word(t, q)
            assert (len(w) if w else None) == reference(code, q)
            if not w:
                misses.append(code)
                continue
            p = 1-q
            assert w == ((1, p, 1), (1, p, 0))
            literal = next(i for i in labels if t.ax[i] == both)
            assert t.form(t.ax[p], t.ax[p]) and not t.ru[q, p]
            assert t.ru[p, q] == single[p] and t.ru[p, p] == single[q]
            groups.setdefault((q, literal), []).append(code)
    rows = sum(check_family(*key, codes, depth) for key, codes in groups.items())
    return dict(eligible=candidates, matched=sorted(c for g in groups.values() for c in g),
                no_word=misses, depth=depth, instances=rows, joins=rows*depth//(depth+1))


if __name__ == '__main__':
    result = search(8)
    assert result['eligible'] == 18 and result['instances'] == 108
    print(json.dumps(result))
