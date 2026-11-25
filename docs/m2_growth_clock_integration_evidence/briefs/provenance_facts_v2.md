# Provenance facts established by the orchestrating session (2026-11-24, 22:04–23:17 GMT) — version 2

This replaces `OPEN/provenance_facts.md` (version 1 said 371 fetched files; the collection went on). Everything
here was read by the orchestrating session over read-only SSH from `liamwelsh@192.168.1.158` (the M5) or from this
repository, by commands whose outputs it saw. The subagent cannot reach the M5: in the manifest cite these facts as
"established by the orchestrating session" and re-verify locally only what the local copies allow.

## Remote commands used (all read-only; no job was started on the M5)
Every remote command string that the session passed to `ssh` up to 23:17:05 GMT (24 invocations; the first, at
22:06:08, failed with "No route to host") is in `SP/gci_orch_evidence/provenance/remote_commands.txt`, extracted
by script from the session's own record — cite that file rather than a list of command names. They read: clock,
system version and load; file names, sizes and modification times (`find`, `stat`, `ls`); file hashes (`shasum`);
file contents through `tar` writing to standard output (and one `cat` of a `lean-toolchain` file); and git
metadata of the atlas repository through `git --no-optional-locks -C <repository> …`. None contains a remote
output redirection into a file, and none starts a build, audit, simulator or other job.

## Where the copies are (READ-ONLY for the subagent)
- `S` = `/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad/gci_sources`
- `S/m5/research/<package>/…` mirrors `/Volumes/TurmiteData/Research/<package>/…` for the 475 fetched source and
  document files; `S/m5_olean/<package>/…` mirrors it for the 8 fetched compiled modules.
- The consolidated list (SHA-256 of the local copy, path relative to `/Volumes/TurmiteData/Research`):
  `SP/gci_orch_evidence/provenance/fetched_files.sha256`, 483 lines. Every one of the 483 local hashes equals a
  hash taken ON the M5 after its fetch, or (51 files) the hash pinned by the dyadic packages' own input lists.
- The author's cross-host review directory (READ-ONLY, not a complete closure):
  `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/cross-host-20261123`
  (30 files; `SOURCE_MANIFEST.json`, read 2026-11-23T23:08:18Z, lists 28 files with remote paths and hashes;
  `SHARED_SOURCE_HASHES.json`). Its 28 local copies match its own hashes. The eight foundational modules that the
  commission names (Walker, History, Returns, FiniteSupport, ConfinedDuration, PrefixReconstruction, VisitFlux,
  VisitFluxSymbols): the M2's files, in the working tree and at `d16bdf03`, have exactly the manifest's hashes.

## The M5 at collection time
- 22:06:52 GMT: its clock equal to the M2's; macOS 27.2; load averages 8.22 4.87 2.88 (it has running work).
  23:09:49 GMT: load averages 3.22 3.82 5.27.
- Atlas repository `/Users/liamwelsh/Documents/Codex/2026-11-19/consider-the-deep-highway-survey-results/work/turmite-lean`:
  HEAD `07281f494c25470735f3cd0f076cf25f5a72419c` (= the reviewed atlas HEAD), branch
  `lean/local-frontier-detours`, clean, `lean-toolchain` = `leanprover/lean4:v4.34.1`, 19 commits, the root-side
  commit being `3faac02` (the M2's stage-7 milestone commit). Same HEAD and clean at 22:16:03.
- Base commit `fa21ae035a476db6c082642f055ffcbf804970b8` exists in the atlas repository (2026-11-20T06:23:14Z); it
  is not an ancestor of the atlas HEAD, no local branch contains it, and it is NOT an object of the M2 repository.
- `TurmiteLean/Parity` tree at the base commit AND at the atlas HEAD: `f125a89329c9af485c0f27015bb660d21a132f1d`
  (223 modules) = the M2 repository's tree at `3faac026e20862a7eb5b15ef8b9a8aa6242296f4`
  (m6-stage7-residual-components), an ancestor of `d16bdf03`. Between `3faac026` and `d16bdf03` the M2 added 12
  Parity modules, modified `Parity/All.lean`, and changed no other library file.
- `TurmiteLean/Highways` at the base commit: 9 files (Atlas, LLLLRRRRRR, LLLRLLLR, LLRLLR, PackedReplay,
  PairedReturns, PrefixCertificate, Recurrence, WordWalker). At the atlas HEAD the only commissioned module
  present is `WordWalker.lean` (blob `1d3215d6cac53e52a351138b40c2124caf17783a`, 2,288 bytes); FourLeftFourRight,
  GrowthClock, AreaClock, ZeroTours are NOT in the atlas HEAD: they live in the research packages.

## The research packages
- Two inventories (size, modification time, path of every file outside build trees) of the eight packages that the
  commission names, started 22:08:06 and 22:16:03 GMT: 17,258 files each, identical (no file added, removed or
  changed in size or modification time). The second also lists `LLRR-triple-test-20261120` (720 files). Newest
  modification time over the nine packages: 2026-11-23 22:03:00 UTC. (`research_before.tsv` sha256 `5ff7fe2a…`,
  `research_after.tsv` sha256 `71d6eceb…`; kept in the session's scratch, not in the repository.)
- Two packages carry a library snapshot under `lean/`: `LLLLRRRR-growth-law-20261120` and
  `LLRR-area-doubling-20261120`. They agree with each other on all 313 common files. Of their non-Highways
  library files, 298 are byte-identical to the M2 working tree, 1 differs (`TurmiteLean/Parity/All.lean`), none is
  absent on the M2 (remote SHA-256, list `S/inventory/research_lean_before.sha256`, against local SHA-256; the
  snapshot modules themselves were NOT fetched).
- Fetched, 475 source and document files in 19 packages: 354 from the eight named packages (22:08–22:14), 17 from
  `LLRR-triple-test-20261120` (the package of `DebtGrowth.lean`), 51 Lean files that the dyadic packages' own
  pinned-input lists name in ten further packages (fetched 22:25:42; needed for the paper audit only), and 53
  reports and manifests of those ten packages. Per package: growth-law 26, area-doubling 43, doubling-parallel 34,
  growth-strategies 42, dyadic-suffix 35, joint-dyadic-35 67, joint-dyadic-36 66, joint-dyadic-37 41,
  triple-test 17, joint-dyadic-34 18, credit-carry 5, deep-miss 9, fixed-band 9, log-charge 14, long-pool 9,
  moving-tail 9, shortfall-count 8, sponsored-deposits 8, tour-tightness 15.
- NOT fetched (data or literal modules): 596 library-snapshot modules (hash only), 520 `proof/literal` and 32
  `proof/compact` Lean modules, all binary/CSV/JSON data other than manifests.
- Fetched, 8 compiled modules (23:10:03 GMT; sizes, times and SHA-256 read on the M5 at 23:09:49 and again after
  the fetch: equal, and equal to the local copies): `LLRR-area-doubling-20261120/lean/.lake/build/lib/lean/TurmiteLean/Highways/{WordWalker,FourLeftFourRight,GrowthClock,AreaClock,ZeroTours}.olean`,
  `LLRR-doubling-parallel-20261120/footprint/build/TourStarts.olean`,
  `LLRR-growth-strategies-20261121/clock/{Clock,EdgeClock}.olean`. The hashes of GrowthClock, AreaClock, ZeroTours
  and TourStarts are the ones pinned by the clock sub-package's own `clock/inputs.sha256`. The M5's
  `lean/lean-toolchain` has the SHA-256 of the M2's `lean-toolchain` (`d5edba4e…`). These files are used for the
  term comparison below only; they are not integrated and not committed.

## The import closure of `clock/EdgeClock.lean` (table: `SP/gci_orch_evidence/provenance/closure_modules.tsv`)
14 growth-side modules, 3,379 lines:
WordWalker → PrefixCertificate → Recurrence → PairedReturns → FourLeftFourRight → GrowthClock → AreaClock →
ZeroTours → Footprint → TourStarts → Triple → DebtGrowth → Clock → EdgeClock
(`Clock` imports `DebtGrowth`, which is in `LLRR-triple-test-20261120`, a package outside the commission's list:
its `proof/DebtGrowth.lean` has the SHA-256 pinned by `clock/inputs.sha256`). Library modules imported directly:
`Parity.Walker`, `Parity.Returns`, `Parity.ConfinedDuration`, `Parity.PrefixReconstruction`,
`Parity.ReflectionLap`; their import closure on the M2 is 53 modules.

## The integrated set (session's own checks after Phase A; outputs in `SP/gci_orch_evidence/orchestrator_checks/`)
- Import closure of the nine new modules: 60 modules = 9 new + 51 library (`new_closure_modules.txt`). Against
  the M5 chain's 53 library modules, two dropped out: `Parity.Reflection` and `Parity.ReflectionLap` (0
  elaboration-affecting command lines in either). No closed Replay module and not `Parity.All` in the closure.
- Source comparison: WordWalker, GrowthClock, AreaClock, ZeroTours byte-identical to the fetched sources; EdgeClock
  identical except line 1; FourLeftFourRight = source lines 2–6 and 39 after a 12-line header; TourStarts = source
  lines 5–76 in one run, then source line 312 and the closing lines; Clock = source lines 6–10 and 327–341 and the
  closing line.
- Context: 112 kept and 195 omitted declarations by name; 0 cases in which an omitted name lies on the
  name-resolution path of a kept module and is used there; elaboration-affecting commands in omitted text: two
  `@[simp]` theorems and three instances in PrefixCertificate (all about omitted types) and file-local `open`
  commands.

## Term comparison of the two builds (session; `SP/gci_orch_evidence/term_correspondence/`)
`olean_compare.lean` read the M5-compiled and the M2-compiled module files as data (`Lean.readModuleData`; nothing
imported, elaborated, evaluated or type-checked) and compared constant by constant after dropping the module part
of private names (the M5 compiled TourStarts, Clock and EdgeClock as root modules). One run, 23:11:23–23:11:30 GMT.
- 413 constants are in both builds: WordWalker 87, FourLeftFourRight 2, GrowthClock 91, AreaClock 63, ZeroTours 55,
  TourStarts 20, Clock 4, EdgeClock 91. Kind, universe parameters, type and value agree for every one of them.
- Strictly identical, binder names included: all 298 constants of WordWalker, FourLeftFourRight, GrowthClock,
  AreaClock and ZeroTours (the M5's `WordWalker.olean` is even byte-identical to the M2's).
- Identical up to binder names (`Expr.eqv`) in the three modules that the M5 compiled under other module names:
  types — TourStarts 13, Clock 2, EdgeClock 57; values — 17, 3, 82. Those types belong to auxiliary `_proof_`
  constants, except three EdgeClock helpers (the private `zero_sum`, `oddTime._f`, `oddTime.match_1`); the
  differing binder names are hygienic names whose text contains the module name; the binder names without macro
  scopes agree in every differing term. Hence every public theorem statement is the same kernel term in both
  builds, binder names included.
- Only in the M5 files: 6 + 64 + 86 constants (FourLeftFourRight, TourStarts, Clock: the omitted declarations with
  their auxiliaries). Only in the M2 files: 0. VisitedBridge has no M5 counterpart.
- What this is not: the comparison does not re-check any proof, and the M5-compiled files were not checked by a
  kernel on the M2.

## Tools for the focused nanoda audit (run later by the session, not by the subagent)
The reviewed audit's binaries exist with the hashes of its manifest (nanoda_bin `44ec7b3f…`, lean4export
`17da1e16…`).
