# Independent nanoda audit of turmite-lean at d16bdf03, and its review

This record documents work that other parties carried out on 2026-11-21: an independent proof audit of this
library with the checker nanoda, made by a Codex audit session, and a separate Codex review of that audit.
Byte-identical copies of the evidence files linked below are in the citation bundle
[m6_nanoda_audit_record_evidence][prov].

## Verdict

The accepted verdict is:

> PASS for the complete stated mathematical scope of turmite-lean at d16bdf037d935e47792cd69f7ad4be4d0413c998.

This wording is the commission's. The Codex audit session's own statement is "PASS for the full mathematical
scope at `d16bdf037d935e47792cd69f7ad4be4d0413c998`" ([REPORT.md][report]); the separate Codex review's is
"Accepted: PASS for the complete stated mathematical scope." ([REVIEW.md][review]). The audited commit is the
stage-13 reachability-exclusion commit, parent `4e2dbd47e4f64951b95b35c5eab717982c34f1d5` ([baseline]).

## What the PASS covers

- All 312 canonical library modules were built afresh in an isolated snapshot ([report]): every project
  `.olean` was compiled into the audit's separate `olean/` directory ([PINS.md][pins]), and the review found
  that the retained [build log][build] "accounts for every one with exit zero".
- The full export contained 18,350 checked declarations: 15,218 project declarations and 3,132 imported
  dependencies ([full-summary.json][fullsum]; "Checked 18350 declarations with no errors", [fullcheck]).
- All 9,967 project theorems were included (`"thm": 9967` in [inventory-summary.json][invsum]).
- All 8,975 named inventory entries were covered, including the 6,602 named parity signatures ([invsum]).
- Private declarations, generated mathematical auxiliaries, definition bodies, opaque bodies and the required
  checking dependencies were included ([report]: "all 299 private project declarations, both opaque values in
  the export"; "generated proof terms, plus their complete checking closures").
- The exported statements, bodies, universes, inductive families and recursor rules were structurally compared
  with the fresh pinned Lean environment ([read-back result][readback]).
- There were no unresolved dependencies or checker disagreements ([report]; `"missing_dependencies": 0` in
  [fullsum]).

The archived inventory is not the checked mathematical scope: its 15,011 kernel records include 93
compiler-generated partial helpers, which were not checked; the 11,354 parity kernel records include 85 of
them ([report]):

| Inventory | Named signatures checked | Archived kernel records | Checked records | Partial helpers |
|---|---:|---:|---:|---:|
| Foundation | 738 | 1,552 | 1,546 | 6 |
| Phase 2 additions | 466 | 562 | 562 | 0 |
| Phase 3 additions | 1,169 | 1,543 | 1,541 | 2 |
| Parity, M6 and stage 13 | 6,602 | 11,354 | 11,269 | 85 |
| **Total** | **8,975** | **15,011** | **14,918** | **93** |

Reconciliation ([report]; [review]): 15,011 archived kernel records minus 93 partial helpers gives 14,918
checked inventory records; adding 299 private declarations and the unnamespaced `hello` definition gives
15,218 project declarations.

## The 93 compiler-generated helpers

Exactly 93 inventoried definitions were compiler-generated partial helpers ending in `._unsafe_rec`
([list][helpers]). They were not checked ("Nanoda cannot check these as logical declarations.", [report]), and
their executable behaviour was not audited. The retained evidence shows:

- the safe mathematical definitions were included ("Their safe mathematical counterparts were exported and
  checked.", [review]);
- starting from all 9,967 project theorems, the recorded closure contains 17,561 declarations
  ([theorem_only_closure.json][closure], from [theorem_only_closure.py][closurepy]; reproduced byte for byte
  by the review, [reprod]);
- no helper is reached and no dependency is unresolved (`"compiler_helpers_reached": 0`,
  `"unresolved_dependency_names": []` in [closure]);
- the Codex review also found no reference to any of the 93 helpers anywhere in the full raw export
  (`"helpers_referenced_anywhere_in_export": 0`, [revres]).

A mathematical PASS is justified because the closure follows every indexed dependency of every project theorem
("types, proof/definition bodies, recursor rules and kernel packages", [closurepy]), every declaration in it
is among the 18,350 that nanoda checked, and it reaches no helper: "they are not unverified premises of the
checked theorems" ([review]). Compiled execution is a different matter and stays outside the scope: "Their
compiled executable behavior, including its correspondence with the safe logical definitions, remains outside
this audit." ([review]).

## Tools, foundations and controls

From the retained manifests ([PINS.md][pins], [tool-versions.txt][tools], [configs/full.json][cfg]): Lean
4.34.1; unpatched lean4export `076e8e57707e813375e8f9da8bf989799ace9680` (tag `v4.34.0`, built with
`ELAN_TOOLCHAIN=leanprover/lean4:v4.34.1`), producing NDJSON format 3.1.0; nanoda_lib 0.4.32 at
`0da9f98feadd3a0a2ef4b3dbcf52a298a6fef929` ("Both upstream source trees remained unpatched."); two checking
workers (`"num_threads": 2`); `"stack_size_bytes": 33554432` ("32 MiB stacks", [report]); the Nat and String
kernel extensions (`"nat_extension": true`, `"string_extension": true`); exactly the permitted axioms
`propext`, `Classical.choice` and `Quot.sound`, the only axioms in the export ([fullsum]); hard errors for
unpermitted axioms (`"unpermitted_axiom_hard_error": true`), with permit-all disabled
(`"unsafe_permit_all_axioms": false`).

Controls ([RESULTS.md][results]): the valid control passed (exit 0, "Checked 4 declarations with no errors",
[validout]); the well-formed ill-typed proof failed at the intended type-equality assertion (exit 101,
`assertion failed: self.def_eq(u, v)` in `check_declar`, [illtrace]); the forbidden-axiom dependency was
rejected by name (exit 1, `unpermitted axiom "AuditControl.forbidden"`, [forbid]). The ill-typed rejection is
a diagnosed assertion, not an unexplained crash, timeout or malformed-input failure: in an otherwise identical
record graph only the theorem's body index was changed ([mutation]), and "Both indices exist and the declared
type remains `True`."; "A failed assertion is this implementation's type-mismatch diagnostic." ([results]);
and the run took 0.01 s of its 90 s limit ([timings]).

The audit's first structural read-back flagged the body of `eq_of_heq` ([pmatch]). The difference concerned
the exporter's erasure of nonlogical metadata and the `letE.nonDep` optimisation hint: the hint was "true in
the installed foundation and false in the export", and "The official exporter always resets this hint."
([NOTES.md][notes]; [diag]). The corrected comparator "models that documented erasure" and matched the
unchanged exports ([notes]; [readback]): "No exporter, checker, proof or export was edited." No proof,
exporter or checker was patched to obtain acceptance.

## The stage-13 theorem

The exact scope of the principal exclusion ([PRINCIPAL.md][principal]):

```lean
¬ ∃ s : Nat,
    s % 2 = 1 ∧
    lapIter s blank = stage13Alternative ∧
    visitedIter s blank emptyVisited =
      visitedIter 13 blank emptyVisited
```

The audit included, as the eight roots of its pilot ([proots]; "Checked 5622 declarations with no errors",
[pilotcheck]; what each proves: [principal]):

1. the actual-history bridge, `W_returnTime`;
2. stage-13 residual occurrence, `exists_blankResidualOccurrence_thirteen`;
3. the paired-change zero-forcing counterexample, `stage13_zero_forcing_counterexample`;
4. the chronological obstruction, `returns_changed_even_cell`;
5. the return-window theorem, `stage13Alternative_return_window`;
6. O1 from the reviewed lists, `visitedIter_nine_ne_thirteen_blank`;
7. the final reachability exclusion, `stage13Alternative_not_return` (the statement above);
8. the conditional M6 composition theorem `handoff_actual`.

The window's closure (3,939 declarations) contains no declaration from the O1/exclusion module; the final
exclusion (closure 3,949) uses both the window and O1 ([principal]; [pilotsum]; the review's
`"window_closure": 3939` and `"exclusion_closure": 3949` in [revres]). "The stage-13 theorem retains
precisely its odd-return and visited-set premises"; it does not exclude every certified alternative or
establish determination on R ([review]).

## The audit and its review

The original audit was carried out by the Codex audit session (the review names the Codex chat "Audit
turmite-lean with nanoda"), from 10:10:21 to 10:25:10 UTC ([start], [finish]). The subsequent review is the
separate Codex review's (so attributed by the commission; [REVIEW.md][review] does not name its author). The
review independently ([review]; [review-results.json][revres]):

- verified source/snapshot binding and retained hashes;
- parsed the full export and checked coverage;
- reproduced the theorem-only closure;
- reran nanoda on all 18,350 declarations ("Checked 18350 declarations with no errors", [revfull]);
- reran all three controls (exits 0, 101 and 1, [reruns]);
- reran the structural read-back ([rbpinned]; [rbpinout]);
- checked the stage-13 dependency relationships.

It did not rebuild the checker/exporter binaries or repeat the original fresh project build.

Two process qualifications:

- On the review's account of the audit chat (by file name, no chat transcript is among the files of either
  evidence directory), the original audit began with three read-only shell calls whose working directory was
  the protected Turmites tree, contrary to that commission's directory restriction. These were inspections,
  not model runs or repository writes. The review: "This does not affect the mathematical PASS."
- The reviewer's first read-back attempt picked up the ambient Lean 4.36.0 library path ("incompatible
  header", [rbfail]; [review.log][revlog]). The reviewer preserved the failure, pinned the runtime environment
  to 4.34.1 (`"ELAN_TOOLCHAIN": "leanprover/lean4:v4.34.1"`, [rbpinned]), and successfully reran the
  read-back. This was a reviewer setup failure, not a project or nanoda disagreement ([review]).

## Resources and limitations

The original audit's measurements, retained as evidence ([report]; [timings.tsv][timings]):

- M2 MacBook Air, 16 GiB memory;
- total audit elapsed time: 14 minutes 49 seconds;
- full nanoda check: 12.50 seconds;
- nanoda peak RSS: 1.32 GiB;
- structural read-back peak RSS: 2.23 GiB.

The reviewer's full nanoda rerun took 12.023 seconds ([reruns]), a separate run. These are workload
measurements, not controlled hardware benchmarks.

The audit adds independent implementation-level assurance about the exported formal proofs. It does not
independently establish that every definition expresses the intended mathematics, validate compiled
execution, prove `OddBlankReturnDataInjective` or `DeterminedByData`, settle other reachability questions, or
constitute empirical validation. In the report's words, it still relies on "the source-to-export connection,
the pinned Lean foundations, nanoda's implementation and the host runtime".

## About this record

Written under the documentation commission of 2026-11-21
([m6_nanoda_audit_instruction_verbatim.md](m6_nanoda_audit_instruction_verbatim.md)): drafted by a Claude Opus
5.5 subagent at max effort under a brief from the orchestrating Claude Fable 5.2 session, which reviewed and
corrected it. Neither took part in the audit or in the review, and neither ran Lean, Lake, nanoda,
lean4export, a repository verifier or the closure checker: no proof check, export or build was repeated or
reproduced here. Each compared every figure and quotation above with the retained evidence, and each of the 54
copies byte for byte with its original ([PROVENANCE.md][prov] sets out the hash comparisons). The two evidence
directories were only read: at the session's last check before the commit their 8,495 files were unchanged in
name, size and modification time.

**Evidence index.** The copies, with their original absolute paths, sizes and SHA-256 values, are listed in
[m6_nanoda_audit_record_evidence/PROVENANCE.md][prov]. The bundle is a citation bundle, not a self-contained,
rerunnable archive; the full evidence remains in the original directories:

- audit: `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-20261121T101021Z-d16bdf03`
- review: `/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts/nanoda-review-d16bdf03-20261121`

[prov]: m6_nanoda_audit_record_evidence/PROVENANCE.md
[report]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/REPORT.md
[pins]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/PINS.md
[tools]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/tool-versions.txt
[baseline]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/baseline
[start]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/start.utc
[finish]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/finish.utc
[timings]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/manifests/timings.tsv
[cfg]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/configs/full.json
[principal]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/coverage/PRINCIPAL.md
[fullsum]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/coverage/full-summary.json
[invsum]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/coverage/inventory-summary.json
[pilotsum]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/coverage/pilot-summary.json
[proots]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/coverage/pilot-roots.txt
[helpers]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/coverage/compiler-helpers.tsv
[results]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/controls/RESULTS.md
[mutation]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/controls/mutation.txt
[notes]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/logs/NOTES.md
[fullcheck]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/logs/full-check.stdout
[pilotcheck]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/logs/pilot-check.stdout
[readback]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/logs/full-match-normalized.stdout
[validout]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/logs/valid-check-ready.stdout
[illtrace]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/logs/illtyped-check-trace.stderr
[forbid]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/logs/forbidden-check-final.stderr
[pmatch]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/logs/pilot-match.stderr
[diag]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/logs/diagnostic-corrected.stdout
[build]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/logs/project-build.stdout
[closure]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/theorem_only_closure.json
[closurepy]: m6_nanoda_audit_record_evidence/nanoda-20261121T101021Z-d16bdf03/theorem_only_closure.py
[review]: m6_nanoda_audit_record_evidence/nanoda-review-d16bdf03-20261121/REVIEW.md
[revres]: m6_nanoda_audit_record_evidence/nanoda-review-d16bdf03-20261121/review-results.json
[reprod]: m6_nanoda_audit_record_evidence/nanoda-review-d16bdf03-20261121/reproduced-theorem-closure.json
[reruns]: m6_nanoda_audit_record_evidence/nanoda-review-d16bdf03-20261121/reruns.json
[revfull]: m6_nanoda_audit_record_evidence/nanoda-review-d16bdf03-20261121/full.stdout
[rbpinned]: m6_nanoda_audit_record_evidence/nanoda-review-d16bdf03-20261121/readback-pinned.json
[rbpinout]: m6_nanoda_audit_record_evidence/nanoda-review-d16bdf03-20261121/readback-pinned.stdout
[rbfail]: m6_nanoda_audit_record_evidence/nanoda-review-d16bdf03-20261121/readback.stderr
[revlog]: m6_nanoda_audit_record_evidence/nanoda-review-d16bdf03-20261121/review.log
