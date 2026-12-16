# A smaller paired-return certificate

16 December 2026 · [#142](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/142) · [Original ae84370](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/ae84370e6325ee8a3839ac13d66cf969cb822cd1) · [Candidate fb5f015](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/fb5f015ad271994cbef3c8c373549e4b30957d72)

The candidate removes **173,683 bytes (11.02%)** of Lean input. The [original proof note](../notes/2026-12-16-independent-test-of-the-paired-return.md) describes the same closed product and its original replay hash. The candidate preserves the [rules](../formal/FrontierResearch/Rules.lean), every explicit name and signature, and all seven dependency checks. In particular, for every `m` and `T`, `Red counter m` still excludes `R P [] m T`. This covers both historical endings under the traditional abstraction rule.

## Where the work went

| Measure | Original | Candidate |
| --- | ---: | ---: |
| Four source files, lines | 1,126 | 1,114 |
| Generated Lean, lines | 22,074 | 22,044 |
| Full stdin, UTF-8 bytes | 1,576,524 | 1,402,841 |
| Fresh replay, seconds | 53.27 | 50.93 |
| Maximum resident set, bytes | 4,383,080,448 | 4,322,557,952 |

The generator grew from 323 to 349 lines. The exclusion note fell from 513 to 475. Syntax (181) and driver (109) did not change. Source counts include comments and prose in the four experiment files and exclude this review.

| Input component, bytes | Original | Candidate |
| --- | ---: | ---: |
| Literal syntax | 17,406 | 17,406 |
| Tracking and relaxed trees | 5,200 | 5,166 |
| Strict descent | 1,812 | 1,599 |
| Six arguments and substitutions | 3,144 | 3,088 |
| Concrete rows | 4,017 | 3,637 |
| Exclusion | 2,970 | 2,733 |
| Positive generator output | 1,541,068 | 1,368,305 |
| Preamble, separators and driver statements | 907 | 907 |

These are the byte lengths of `lean_syntax()`, the five proof blocks after the preamble, and `positive()`, with the remainder counted once. The numbered `Walk` substitutions alone went from 1,004,211 to 895,337 bytes.

## Proof changes and review

* [Positive derivation](../experiments/paired-return-independent/positive.py). Of 779 applications, 570 already agree, 168 need only domain reduction, 11 only argument reduction and 30 both. The original used two typing reductions per application. The candidate uses 239 in total for this step, saving 1,319. `appExact` still requires the actual codomain substitution. `appDomain` reduces the product domain, and the unchanged statement of `appGood` handles the general case. The generated `Red` proofs keep all 347 calls to the beta-step lemma and use 283 transitivity nodes instead of 970.
* [Substitutions](../experiments/paired-return-independent/positive.py). Omitting the default depth or passing zero explicitly gives separate Python cache entries. The candidate keeps both names and uses the earlier proof for each of 113 repeated statements. At a safe subterm Lean infers the substitution from the enclosing judgment. This saves text without changing that proof obligation. Keeping all numbered helpers limits the size saving.
* [Tracking and descent](../experiments/paired-return-independent/negative.md). Four lifted binders suffice for both shifts. Closedness of the product over `lowP` and `lowQ` gives the two substitution identities for `bump`. Lookup now shares the first shift and uses `Sup.up` for the second, even if either declaration reduced. Contracting the prefix before supplying the next argument gives six beta steps with five application congruences instead of fifteen.
* A single nested match in `loss` failed because Lean could not invert the sum of the two tree sizes. Splitting at the argument tree preserves the two inversions, the product premise of abstraction and the strict decrease. A fully nested `feed` term also left an intermediate lambda unresolved. Naming the first contraction and the intermediate prefixes fixes inference.

Independent read-only reviews checked the negative diff and compared all 15,443 numbered statements literally. The positive review also checked each reused statement against its earlier proof and independently reconstructed the four application cases. This review concerns proof size and equivalence to the pinned check. It makes no new claim about historical interpretation or a smaller witness.

## Replay and declaration audit

From the repository root on each revision, with the pinned Lean on PATH, the timed command was

```sh
export LEAN_NUM_THREADS=1
/usr/bin/time -l nice -n 10 python3.12 -B experiments/paired-return-independent/replay.py
```

Both default runs passed with ten freshly compiled imports on macOS arm64, Python 3.12.4 and Lean 4.33.1 (`819816b2e0a3bf405af45ae5c7af2491d8f5bee6`). The driver uses one thread, synchronous elaboration and warnings as errors. The candidate also passed `--negative` alone. Each timing and maximum RSS is one observation including the import build. File cache and other workloads can affect both. The extended audit below ran separately.

| SHA-256 | Digest |
| --- | --- |
| Original stdin | `811a1d6c64ecb869efd9c0ee330604efa431b9d3cebac2a3d19c1c200de13fd0` |
| Candidate stdin | `32a0b7a5d9f09bc9cad84d8b06f32b82e3f014c767b802b1d895a9d47bc4e820` |
| Ten import sources in driver order, both | `74f5f241bef4e33fee03d70d137c607ca7a3495c9f708b6f5d85ae2fbbdf1a7f` |
| Original declarations and axiom reports, both | `8a675ee1f8de56477115ac7e0d1883eb1a832bb37bf81c9bf2a1a1eb244ead6f` |

**PASS.** All 21,581 original explicit signatures and all 15,512 original theorem dependency reports matched. The inventory covers source declarations, including the numbered helpers, and excludes Lean-generated auxiliaries. The 6,063 definitions, three abbreviations and three inductives also match in source. Of the original theorems, 7,295 use no axioms, two use only `propext`, and 8,215 use `propext` and `Quot.sound`. The only additions, `SeedProof.appDomain` and `SeedProof.appExact`, each use no axioms. The seven standard reports remain exactly `propext` and `Quot.sound`.

To repeat the extended audit, use the following in the experiment directory with `python3.12 -B -` on each revision. It appends queries to the same stdin and keeps the driver's checks. Hash only the appended output for the original names, in sorted order, preserving line endings.

```python
import contextlib, hashlib, io, re, replay

kernel = replay.kernel
def audit(src, args):
    decls = {}
    scope = ""
    for line in src.decode().splitlines():
        if line == "namespace SeedProof":
            scope = "SeedProof."
        if line == "end SeedProof":
            scope = ""
        m = re.match(r"^(theorem|def|abbrev|inductive) ([\w.]+)", line)
        if m:
            name = scope + m[2]
            assert name not in decls
            decls[name] = m[1]
    extra = sorted(decls.keys() & {"SeedProof.appDomain", "SeedProof.appExact"})
    prefix = "FrontierResearch.Paired."
    queries = ["set_option pp.all true"]
    for name in sorted(decls.keys() - set(extra)):
        queries.append(f"#check @{prefix}{name}")
        if decls[name] == "theorem":
            queries.append(f"#print axioms {prefix}{name}")
    assert len(queries) == 37094
    queries.extend(f"#print axioms {prefix}{name}" for name in extra)
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        kernel(src + ("\n" + "\n".join(queries) + "\n").encode(), args)
    marker = f"'{prefix}historical' depends on axioms: [propext, Quot.sound]\n"
    lines = out.getvalue().split(marker, 1)[1].splitlines(keepends=True)
    for name in reversed(extra):
        assert lines.pop() == f"'{prefix}{name}' does not depend on any axioms\n"
    print(hashlib.sha256("".join(lines).encode()).hexdigest())

replay.kernel = audit
replay.main()
```

The scoped repository checks covered the registry, index, manifest, local links, exploration freeze and whitespace. The general reproduction suite creates another checkout and test fixtures with frozen extensions, so it was outside this run. The branch remains separate from main. If adopted, the proof note will need the new measurements and hash alongside the original evidence.
