# Kernel replay coverage

13 December 2026 · [A066](../research/approaches/A066.md) · [Issue 69](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/69)

## Why the command changed

Read [LeanChecker.lean](https://github.com/leanprover/lean4/blob/v4.33.1/src/LeanChecker.lean#L12-L118) in the pinned installation. In default mode each target selects the target and every module below its name prefix on the search path. The checker replays each module against its imports. A loop over a library name and its submodules repeats this work.

In fresh mode the checker accepts one module. It replays the constants in the imported environment from an empty kernel environment. A name prefix no longer guarantees coverage. [The header reader](../scripts/ReplayImports.lean) uses the same import and default options as Lean's [withImportModules](https://github.com/leanprover/lean4/blob/v4.33.1/src/lean/Lean/Environment.lean#L2438-L2464). It reads the actual module list from compiled files. The proof has no dependency on this tool.

[The script](../scripts/check_formal.py) still builds the defaults, gives Lake each explicit module target in a single additional command, and checks every declared axiom set. It takes the shortest audited prefixes. The union of their actual imports must contain every audited module and every library source below those prefixes. Each root gets a fresh replay. This project has one library root. The test for an extra root checks that it is still replayed. Shared imports between disjoint roots could be checked twice.

## Tests and limits

```sh
python3.12 -m unittest discover -s tests -p test_formal.py
```

All twelve tests passed. A fixture with a child module checks the actual argument list and invocation count. Another source without an audit entry must still appear in the header. Omitting it fails before replay. With the header intact a simulated checker error still fails the gate. A version mismatch, build error, changed axiom set and attempted permission for a proof placeholder remain failures.

In the clean checkout of [83bd34a](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/83bd34aae4874b26914c862b5b49ae70e2cb91d3), an independent list of paths under formal/FrontierResearch plus the root agreed with all 136 project names from the compiled header. The safe reader emitted the same import list as the toolchain's scoped import operation. Fresh kernel replay passed. We stopped the old per-module loop after the original full prefix replay. Its interrupted receipt records exit −15. The [combined run](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/66) checks the new end-to-end command on all released sources.

Only a clean checkout rules out stale local build files. This test uses Lean's own kernel. Mathematical interpretation and the choice of audited declarations still need separate review.

## End-to-end result

[Combined formal check](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/commit/8cf631970ba56c0e2e335db39a6cb772526fa3a3) on 13 December 2026, Lean 4.33.1 and Python 3.12.5. All 38 tests, the exact axiom comparison for 1,173 declarations and fresh kernel replay of 180 local modules passed. All 486 tracked files matched the source hashes, including 185 formal inputs. Exit code 0. The empty experiment manifest at that revision gave INFRASTRUCTURE_ONLY. The [separate diagnostic](../experiments/records/E001.md) has since been registered. Its UNKNOWN status has no bearing on the kernel check.

```sh
LEAN_NUM_THREADS=1 python3.12 scripts/reproduce.py --formal --output "$(mktemp -d -t TLCA-23-check.XXXXXXXX)/results"
```
