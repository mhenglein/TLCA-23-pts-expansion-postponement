# One test for expansion postponement

[Four-page PDF](../output/pdf/parallel-development.pdf) · [Source](parallel.py) · [Review](../reviews/parallel-paper.md)

Theorem 1 gives an exact test for historical EP using one complete development of an abstraction. Theorem 2 shows that a type can require arbitrarily many rounds even when the term only needs one. The unrestricted test remains open.

Run `python3 paper/parallel.py` with the same tools as the first note below. The new paper links to revision 609de5b. Both notes share [layout.py](layout.py).

# One codomain for two premises

[Four-page PDF](../output/pdf/one-codomain.pdf) · [Source](build.py)

This note proves a local characterization and separates the printed replacement from historical EP. The unrestricted condition remains open here.

To rebuild, run `python3 paper/build.py` with ReportLab 4.4.9 on macOS using the STIX Two Text, Arial, Arial Bold and Arial Unicode fonts in the system supplemental fonts directory. The mathematical verification does not require these fonts. Use `python3.12 scripts/check_formal.py` with Lean 4.33.1.

The PDF links to the exact proof sources at be88607. The build uses ReportLab's invariant mode, so its internal timestamp is fixed.
