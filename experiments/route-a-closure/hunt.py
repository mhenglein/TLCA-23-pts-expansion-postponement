"""Route A. Transport a positive derivation and check both EP endings."""
from collections import Counter
from random import Random
import argparse
import json

from beta import Limit, bounded, head, inst, steps
from checker import Batch, relations
from loops import S, x, y, z, app, lam, arr, pi, loop, frame, head_step


def tables(n):
    if n == 2:
        return tuple(range(4096))
    # Fixed cyclic Ax, two outputs for 0 and two results for (0,0).
    # Sample reproducibly excluding duplicates.
    facts = relations(n)
    req = {(i, (i+1) % n) for i in range(n)}
    req.update([(0, 0), (0, 0, 0), (0, 0, n-1)])
    rng = Random(230136 + n)
    codes = set()
    while len(codes) < 1024:
        codes.add(sum(1 << i for i, r in enumerate(facts) if r in req or rng.getrandbits(1)))
    return tuple(sorted(codes))


def operators(n):
    # Mix X with additional literal sorts, dependent domains and erasure.
    yield 'identity', x
    yield 'frame', frame(x)
    yield 'copy', arr(x, x)
    yield 'diagonal', app(lam(S, arr(x, x)), x)
    for j in range(1, n):
        t = ('s', j)
        yield f'prefix{j}', arr(t, x)
        yield f'suffix{j}', arr(x, t)
        yield f'erase{j}', app(lam(t, y), S)
        yield f'apply{j}', pi(arr(S, t), app(x, y))
        yield f'under{j}', pi(x, app(lam(t, z), S))


def targets(batch, ctx, term):
    """Known R assignments only. R implies D even for a non-normalizing type."""
    valid, _ = batch.valid(ctx)
    out = batch.infer(ctx, term)
    ts = {}
    for t, bits in out.types.items():
        if not (use := valid & bits):
            continue
        ts[t] = ts.get(t, 0) | use
        try:
            h = head(t)
            if h[0] == 's':
                ts[h] = ts.get(h, 0) | use
        except Limit:
            pass
    return ts


def compare(batch, name, ctx, before, new_ctx, after, ts, totals):
    """D witnesses use ordinary subject reduction or one context conversion."""
    for target, source in ts.items():
        answer = batch.ep(new_ctx, after, target)
        totals['ordinary'] += source.bit_count()
        totals['context' if ctx != new_ctx else 'contraction'] += source.bit_count()
        totals['ends'] += (source & answer.yes).bit_count()
        totals['unknown'] += (source & answer.unknown).bit_count()
        bad = source & answer.no
        if bad:
            code = batch.codes[(bad & -bad).bit_length()-1]
            # This is a candidate. Do not count it as a theorem.
            print(json.dumps(dict(status="UNKNOWN", summary="candidate requires replay",
                                  name=name, code=code, sorts=batch.n, ctx=ctx,
                                  before=before, new_ctx=new_ctx, after=after, target=target)))
            raise SystemExit(2)


def changes(batch, name, a, b, totals):
    """A ->* B. For either direction require both declarations to be valid."""
    candidates = (
        lam(S, y), lam(x, x), pi(x, S), app(x, S), app(x, lam(S, x)),
        lam(S, app(y, x)), lam(S, app(y, S)), pi(S, app(y, S)),
        lam(arr(x, S), app(x, y)), lam(x, app(y, x)),
    )
    for old, new in ((a, b), (b, a)):
        ok, unsure = batch.valid((new,))
        totals['declaration_unknown'] += (unsure & ~ok).bit_count()
        for t in candidates:
            ts = {ty: use & ok for ty, use in targets(batch, (old,), t).items() if use & ok}
            # Flag any incomplete source analysis separately from answers
            # to the ordinary judgments that actually entered the search.
            totals['incomplete_sources'] += (batch.infer((old,), t).uncertain & ok).bit_count()
            compare(batch, name, (old,), t, (new,), t, ts, totals)


def investigate(n, name, body, cap):
    codes = tables(n)
    # Recover all known sort typings before restricting subsequent work.
    start = loop(body)
    first = Batch(n, codes, cap=cap, queries=60000)
    seed = first.sorts((), start)
    typed = seed.types.get(0, 0)
    totals = Counter(tables=len(codes), typed=typed.bit_count(),
                     input_unknown=(seed.uncertain & ~typed).bit_count())
    if not typed:
        return totals
    restricted = [c for i, c in enumerate(codes) if typed >> i & 1]
    batch = Batch(n, restricted, cap=cap, queries=60000)
    # Each branch starts from a typed seed. Compare every direct contraction,
    # including those in written annotations, and every prefix of the unfold.
    todo = list(dict.fromkeys(steps(start)))
    t = start
    for _ in range(6):
        t = bounded(head_step(t, inst))
        if t not in todo:
            todo.append(t)
    assert t == inst(body, loop(body, 1))
    totals['reducts'] = len(todo)
    for reduct in todo:
        compare(batch, name, (), start, (), reduct, {S: batch.all}, totals)
    # The two contexts have the same old variables and a convertible
    # declaration with a formation proof on each side.
    batch.clear()
    changes(batch, name, start, t, totals)
    return totals


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--sorts', type=int, choices=(2, 3, 4), nargs='+', default=[2, 3, 4])
    parser.add_argument('--cap', type=int, default=64)
    parser.add_argument('--only')
    args = parser.parse_args()
    total = Counter()
    for n in args.sorts:
        for name, body in operators(n):
            if args.only and args.only != name:
                continue
            result = investigate(n, name, body, args.cap)
            total.update(result)
            print(json.dumps(dict(n=n, operator=name, **result)), flush=True)
    assert total['ordinary'] and total['ordinary'] == total['ends'] + total['unknown']
    print(json.dumps(dict(status="UNKNOWN", summary="bounded typed-loop search",
                          cap=args.cap, **total), sort_keys=True))


if __name__ == '__main__':
    main()
