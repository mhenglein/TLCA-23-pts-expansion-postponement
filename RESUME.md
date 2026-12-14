# TLCA 23 · Research checkpoint

14 December 2026 · [Verified baseline](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/ea6ef3fa6c24fd7a97c5da94fd03d8e18a344ac5) · [Coordination issue](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/issues/122) · [Previous draft](https://github.com/mhenglein/TLCA-23-pts-expansion-postponement/tree/1ada36faf83d64712d1e18bcbdc6050ce8ecf197)

Main is at `ea6ef3fa6c24fd7a97c5da94fd03d8e18a344ac5`. The research checkout was at `3a39ca39809e56748e66d3d1748da434a17d4cfb` when these files were selected. Use main for citations. Treat any additions below as provisional.

## Where to resume

C092 supersedes the last draft. Test the restricted fixed identity application after five complete developments. A counterexample must lose all further reduction-only sorts, not just a particular sort at one stage.

## Verification

Read the issue for current ownership and later checks before resuming. Run the following from a clean checkout with the pinned tools.

```sh
python3 -B scripts/check.py && python3 -B scripts/check_formal.py
```

The published baseline has its own checks. This snapshot has been checked for file integrity only. New files may lack imports, registration, tests or review. Confirm the relevant results independently and carry only verified changes to a fresh branch from main. Keep this file off main.

## Differences from main

The files match main. The previous draft is superseded. Only this resumption note is additional.
