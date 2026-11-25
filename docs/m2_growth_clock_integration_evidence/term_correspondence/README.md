# Term comparison of the M5 build and the M2 build of the integrated modules

Made by the orchestrating session (Claude Fable 5.2) on 2026-11-24, after Phase A, as a check beyond the brief:
is each integrated declaration the same kernel term on both machines?

## What was compared
For each of the eight modules that come from the M5, the compiled module file (`.olean`) of the M5 build and the
one of the M2 build:

- M5 files (fetched read-only at 23:10:03 GMT; sizes, times and SHA-256 read on the M5 before and after the fetch,
  equal, and equal to the local copies: `../provenance/olean_before.tsv`, `../provenance/olean_after.tsv`):
  `LLRR-area-doubling-20261120/lean/.lake/build/lib/lean/TurmiteLean/Highways/{WordWalker,FourLeftFourRight,GrowthClock,AreaClock,ZeroTours}.olean`,
  `LLRR-doubling-parallel-20261120/footprint/build/TourStarts.olean`,
  `LLRR-growth-strategies-20261121/clock/{Clock,EdgeClock}.olean`, all under `/Volumes/TurmiteData/Research`.
  The hashes of GrowthClock, AreaClock, ZeroTours and TourStarts are the ones that the M5 clock sub-package pins in
  its own `clock/inputs.sha256`.
- M2 files: `.lake/build/lib/lean/TurmiteLean/Highways/<Module>.olean`, as built in Phase A of this milestone
  (`m2_olean_hashes.txt`). They are build products and are not committed; neither are the M5 files.

## How
`olean_compare.lean.txt` (run as `nice -n 19 lean --run olean_compare.lean <label> <M5 file> <M2 file> …` with the
pinned Lean 4.34.1, 23:11:23–23:11:30 GMT, exit 0) reads both files as data with `Lean.readModuleData`. It imports
no module and elaborates, evaluates and type-checks nothing. Constants are matched by name after dropping the
module part of private names (`_private.<module>.0.<name>` becomes `_private.<name>`): the M5 compiled
TourStarts, Clock and EdgeClock as root modules. For each constant in both files it compares the kind, the
universe parameters, the type, the value (definitions, theorems, opaque constants), and for inductive types,
constructors and recursors their structural data, with `Expr.equal` (binder names and annotations count) and
`Expr.eqv` (alpha equivalence; binder annotations ignored). Output: `olean_compare_out.txt`.
`olean_alpha_detail.lean.txt` (three runs, one per root-compiled module; outputs `olean_alpha_detail_*.txt`) lists
what differs in the terms that are equal only under `Expr.eqv`. Its first run failed on a field name of the
session's script (`mainModule`; the pinned Lean has `ctx`); it was corrected and rerun.

`olean_term_status.lean.txt` (one run, 23:41:13–23:41:20 GMT, exit 0, after checking that the M2 module files
still had the hashes of `m2_olean_hashes.txt`) writes the same comparison out in full, one row per constant:
`term_status.tsv` (569 rows: 413 constants in both builds, 156 only in the M5 files; no row says DIFFERENT).

## Result
- 413 constants are in both builds: WordWalker 87, FourLeftFourRight 2, GrowthClock 91, AreaClock 63,
  ZeroTours 55, TourStarts 20, Clock 4, EdgeClock 91. For every one of them the kind, the universe parameters,
  the type and the value agree (no line of the output reports a difference in type, value or remaining data).
- Strictly identical, binder names included: all 298 constants of the five modules compiled under the same module
  name on both machines. The M5's `WordWalker.olean` is byte-identical to the M2's.
- Identical up to binder names in the three root-compiled modules: types — TourStarts 13, Clock 2, EdgeClock 57;
  values — 17, 3, 82. All those types belong to auxiliary `_proof_` constants except three EdgeClock helpers (the
  private `zero_sum`, `oddTime._f`, `oddTime.match_1`). The differing binder names are hygienic names, whose text
  contains the name of the module being compiled; the binder names without macro scopes, collected over the
  subterms of each differing term, agree as sorted lists in every such term.
- Consequently every public theorem statement of the integrated M5 modules is the same kernel term in both builds,
  binder names included.
  In `term_status.tsv`: 81 public named theorems are in both builds, and the type of each is `identical`.
- Only in the M5 files: 6 (FourLeftFourRight) + 64 (TourStarts) + 86 (Clock) constants — the declarations that
  were not integrated, with their auxiliaries. Only in the M2 files: none.
- `VisitedBridge` is new in this milestone and has no M5 counterpart.

## What this is not
No proof was re-checked by this comparison, and the M5-compiled files were not checked by a kernel on the M2. The
kernel checks of this milestone are the pinned Lean's (verification run) and nanoda's (focused audit), both on
the M2 build.
