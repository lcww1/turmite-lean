# Provenance facts established by the orchestrating session (2026-11-24, 22:04–22:16 GMT)

Everything here was read by the session over read-only SSH from `liamwelsh@192.168.1.158` (the M5) or from this
repository, by commands whose outputs it saw. You cannot reach the M5; cite these facts as "established by the
orchestrating session" and re-verify locally only what the local copies allow (sizes, SHA-256 of the fetched files).

## Where the copies are (all READ-ONLY for you)
- `S` = `/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/gci_sources`
- `S/m5/research/<package>/…` mirrors `/Volumes/TurmiteData/Research/<package>/…` on the M5 for the fetched files
  (371 files: 354 from the eight packages named by the commission, 17 from `LLRR-triple-test-20261120`).
- `S/inventory/`: `research_before.tsv` and `research_after.tsv` (size, mtime epoch, path of every file outside
  build trees: 17,258 files of the eight packages; `research_after.tsv` also lists the 720 files of the
  triple-test package), `research_lean_before.sha256` (remote SHA-256 of all 1,336 Lean files of the eight
  packages), `fetch_list_research.txt`, `fetched_remote_after.sha256`, `fetched_local.sha256`,
  `fetch_list_triple_test.txt`, `fetched_local_triple_test.sha256`, `triple_test_listing.txt`,
  `atlas_git_listing.txt` (blob ids of `TurmiteLean/Highways` at the base commit and at the atlas HEAD; branches).
- The author's cross-host review directory (READ-ONLY, not a complete closure):
  `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/cross-host-20261123`
  (30 files; `SOURCE_MANIFEST.json`, read 2026-11-23T23:08:18Z, lists 28 files with remote paths and hashes;
  `SHARED_SOURCE_HASHES.json`).

## The M5 at collection time
- Clock equal to the M2's (22:06:52 GMT); macOS 27.2; load averages 8.22 4.87 2.88 (it has running work).
- Atlas repository `/Users/liamwelsh/Documents/Codex/2026-11-19/consider-the-deep-highway-survey-results/work/turmite-lean`:
  HEAD `07281f494c25470735f3cd0f076cf25f5a72419c` (= the reviewed atlas HEAD), branch
  `lean/local-frontier-detours`, clean, `lean-toolchain` = `leanprover/lean4:v4.34.1`, 19 commits, the
  root-side commit being `3faac02` (the M2's stage-7 milestone commit). Same HEAD and clean at 22:16:03.
- Base commit `fa21ae035a476db6c082642f055ffcbf804970b8` exists in the atlas repository (2026-11-20T06:23:14Z,
  "Exclude drifting highways by recurrent mirror symmetry for LLLLRRRRRR and paired words"); it is not an
  ancestor of the atlas HEAD, no local branch contains it, and it is NOT an object of the M2 repository.
- `TurmiteLean/Parity` tree at the base commit AND at the atlas HEAD: `f125a89329c9af485c0f27015bb660d21a132f1d`
  (223 modules) = the M2 repository's tree at `3faac026e20862a7eb5b15ef8b9a8aa6242296f4`
  (m6-stage7-residual-components), an ancestor of `d16bdf03`. Between `3faac026` and `d16bdf03` the M2 added 12
  Parity modules, modified `Parity/All.lean`, and changed no other library file.
- `TurmiteLean/Highways` at the base commit: 9 files (Atlas, LLLLRRRRRR, LLLRLLLR, LLRLLR, PackedReplay,
  PairedReturns, PrefixCertificate, Recurrence, WordWalker). At the atlas HEAD the only commissioned module
  present is `WordWalker.lean` (blob `1d3215d6cac53e52a351138b40c2124caf17783a`, 2,288 bytes);
  FourLeftFourRight, GrowthClock, AreaClock, ZeroTours are NOT in the atlas HEAD: they live in the research
  packages.

## The research packages
- Inventories at 22:08:06 and 22:16:03: identical (no file added, removed or changed in size or modification
  time; newest modification time over the nine packages: 2026-11-23 22:03:00 UTC).
- Two packages carry a library snapshot under `lean/`: `LLLLRRRR-growth-law-20261120` and
  `LLRR-area-doubling-20261120`. They agree with each other on all 313 common files. Of their non-Highways
  library files, 298 are byte-identical to the M2 working tree, 1 differs (`TurmiteLean/Parity/All.lean`),
  none is absent on the M2 (remote SHA-256 against local SHA-256; the snapshot modules were NOT fetched).
- Their `TurmiteLean/Highways` modules: 9 blob-identical to the base commit; not in the base: growth-law adds
  DiagonalGrowth, FourLeftFourRight, GrowthClock, LayerGrowth; area-doubling also adds AreaClock,
  FiniteDoubling, FiniteMass, MassBlock00–07, PooledSweep, SweepWitness, ZeroTours.
- Fetched files: each has the inventory's size; each has the remote SHA-256 taken after the fetch; each Lean
  file also the remote SHA-256 taken before it. The 19 research files that the cross-host manifest lists have
  its hashes (unchanged since 2026-11-23).
- NOT fetched (data or literal modules): 596 library-snapshot modules (hash only), 520 `proof/literal` and 32
  `proof/compact` Lean modules, all binary/CSV/JSON data other than manifests.

## The import closure of `clock/EdgeClock.lean` (table: `closure_modules.tsv`)
14 growth-side modules, 3,379 lines:
WordWalker → PrefixCertificate → Recurrence → PairedReturns → FourLeftFourRight → GrowthClock → AreaClock →
ZeroTours → Footprint → TourStarts → Triple → DebtGrowth → Clock → EdgeClock
(`FourLeftFourRight` imports `PairedReturns`; `Footprint` and `PairedReturns` import `Parity.ReflectionLap`;
`Clock` imports `DebtGrowth`, which is in `LLRR-triple-test-20261120`, a package outside the commission's
list: its `proof/DebtGrowth.lean` has the SHA-256 pinned by `clock/inputs.sha256`).
Library modules imported directly: `Parity.Walker`, `Parity.Returns`, `Parity.ConfinedDuration`,
`Parity.PrefixReconstruction`, `Parity.ReflectionLap`; their import closure on the M2 is 53 modules
(`m2_library_closure_from_edgeclock.txt`), none missing, no Replay module, not `Parity.All`.
The clock sub-package's own pinned inputs: `S/m5/research/LLRR-growth-strategies-20261121/clock/inputs.sha256`;
its kernel log: `…/clock/kernel.log`.

## Tools for the focused nanoda audit (used later by the session, not by you)
The reviewed audit's binaries exist with the hashes of its manifest (nanoda_bin `44ec7b3f…`, lean4export
`17da1e16…`).
