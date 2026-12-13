# Focused exporter and nanoda check of the two last-visit and support-arc modules

Run by the orchestrating session of this milestone (Claude Fable 5.2) on the M2, one Lean, exporter or nanoda
process at a time, each under `nice -n 19` (started so by the helper of the scripts), in a workspace of its own
outside the repository. The eight steps ran as one chain, TWICE (`scripts/run_nanoda_lvs.sh.txt` is the runner; its
argument selects the script set and the workspace):

- a development run from 2026-12-13 00:45:17 GMT to 2026-12-13 00:50:06 GMT, on the two modules as the subagent
  first handed them back (`step_outputs/s01_to_s08_first_run_on_the_bytes_of_handback_1_output.txt`);
- THE RUN OF RECORD from 2026-12-13 01:10:39 GMT to 2026-12-13 01:15:29 GMT, on the final bytes of the two modules
  (their digests are in `../orchestrator_checks/frozen_eight.sha256`)
  (`step_outputs/s01_to_s08_run_of_record_output.txt`). Between the two runs the subagent corrected two
  documentation citations in `SupportArcs.lean`: the session's diff of the two snapshots of that file shows two
  changed hunks and no added or deleted one, both inside comments (lines 83 to 86 of the module's opening
  documentation block; the one-line documentation comment at line 114); `LastVisit.lean` is byte-identical in the
  two snapshots. The two runs' exports have the same sha256.

The figures below are the run of record's, except where a sentence names the development run or a comparison that
the session made afterwards. The files under `configs/`, `controls/`, `coverage/`, `logs/` and `manifests/` are the
run of record's: the session's staging tool (`../process/stage_nanoda_lvs.py`) copied them from that run's
workspace, some of them under a name with an inert ending, except two that it wrote itself from files of that
workspace: the joined module build logs (`logs/module-build-logs.txt`) and the digests of the export and the
fixtures (`manifests/exports_and_fixtures.sha256`). The section Files at the end says what `scripts/` and
`step_outputs/` hold. Each step started after the exit of the one before it. The development run lay between the
subagent's first hand-back call (stamped 2026-12-13T00:44:17.676Z in the session's copy of the subagent's record)
and the session's next message to it (2026-12-13T00:51:37.991Z). The run of record lay between the subagent's second
hand-back call (2026-12-13T01:09:52.477Z) and the session's next message to it (2026-12-13T01:15:46.225Z). That copy
holds no tool call of the subagent between either pair of stamps. Another party's builds shared the machine during
the round: durations say nothing about the proofs.

The checker is independent of Lean's own kernel in implementation (nanoda, a separate checker, fed by a separate
exporter); the check is NOT independent of this session, which also fixed the statements and directed the work, nor
of Lean's elaborator and of the exporter: the reviewed lean4export writes the export from the environment that Lean
compiled. It covers the new declarations and their dependency closure, exported from an isolated snapshot of the
final sources and checked by the pinned nanoda with controls. It covers nothing else.

## Result

**nanoda: `Checked 3638 declarations with no errors`** (exit 0, empty standard error).

- The 3,638 declarations are the complete dependency closure of the 33 constants that the two modules
  `TurmiteLean/Highways/PlateauLastVisitSupportArcs/LastVisit.lean` and
  `TurmiteLean/Highways/PlateauLastVisitSupportArcs/SupportArcs.lean` define (all theorems; 29 with private names).
  By defining module (step 8, `coverage/defining-modules-summary.json`): {"Lean core library": 2402, "other modules
  of this project": 1140, "plateau first-contact modules": 23, "new PlateauLastVisitSupportArcs modules": 33,
  "plateau north-edge-history modules": 10, "plateau end-strip modules": 6, "plateau top-right-cell module": 24}. By
  kind: 2,058 theorems, 1,178 definitions, 119 inductive types, 154 constructors, 121 recursors, 4 quotient
  primitives, 1 opaque constant, 3 axioms.
- The only axioms in the export are `propext`, `Classical.choice` and `Quot.sound`; the policy admits exactly these,
  as a hard error otherwise.
- The export is exactly the closure of the selected roots (0 declarations outside it, 0 dependencies missing), and
  nanoda's count equals the number of declaration records indexed from the export's bytes.
- Read-back with the reviewed comparator: `Matched 3638 declaration records to pinned import environment: types,
  available bodies, universe parameter lists, declaration kind, inductive families and recursor rules.`
- One closed module lies in the import closure and is named in `coverage/closed-modules-in-closure.txt`
  (['TurmiteLean.Parity.ReplayTraversal']); the chain compiles it as a dependency and displays none of its content.

## Controls (positive and negative; none computes a stage, a lap, a walk or a footprint)

Same binary and policy throughout.

- Positive: the reviewed audit's valid fixture, exit 0 (`Checked 4 declarations with no errors`); and the real
  export itself, above.
- Negative, the reviewed audit's two fixtures: an ill-typed body, exit 101 (the kernel's definitional-equality
  assertion); a forbidden axiom, exit 1 (`export file declares unpermitted axiom "AuditControl.forbidden"`).
- Negative, on this check's own export: FOUR mutation controls, one for each public theorem. In each, ONE record of
  the export is changed (the theorem is given its own statement expression as its body) and nothing else (one line
  of 498,780 differs, in the body index only). Each mutated export was rejected with exit 101 on the same assertion:
  a type error found by the checker. The unmutated export's sha256 was the same after each.

  | public theorem | mutated line | wall time |
  |---|---|---|
  | `topRight_cell_north_history_eq_natParity_last_pass` | 498,780 | 1.483 s |
  | `topRight_cell_last_pass_exchanged` | 494,130 | 1.558 s |
  | `topRight_cell_side_history_eq_natParity_last_pass` | 498,552 | 1.517 s |
  | `not_both_entry_sides_support_of_gap_three` | 264,607 | 1.878 s |

## Root coverage, and source and export correspondence

- **Roots: exact coverage of the new declarations.** Lean lists every constant whose defining module is one of the
  two new modules: 33 (`coverage/source-declarations.jsonl.txt`), all theorems, no definition; by module
  {'TurmiteLean.Highways.PlateauLastVisitSupportArcs.LastVisit': 15,
  'TurmiteLean.Highways.PlateauLastVisitSupportArcs.SupportArcs': 18}; 0 partial helpers. All are safe and all are
  export roots (`coverage/focused-roots.txt`).
- **Closure of each public theorem** (`coverage/focused-summary.json`):

  | public theorem | declarations in its closure | of them new constants | other constants of this project |
  |---|---|---|---|
  | `topRight_cell_north_history_eq_natParity_last_pass` | 3,619 | 15 | 1,170 |
  | `topRight_cell_last_pass_exchanged` | 3,593 | 9 | 1,151 |
  | `topRight_cell_side_history_eq_natParity_last_pass` | 3,601 | 10 | 1,158 |
  | `not_both_entry_sides_support_of_gap_three` | 3,342 | 18 | 1,014 |

- **Agreement with the subagent's own inventory.** On the bytes of the subagent's first hand-back, the development
  run's inventory and the subagent's own (`../subagent/phase1/inventory_out_2.txt`) hold 33 kernel names each: the
  same set, with the same kind and the same defining module for each of the 33
  (`step_outputs/inventory_compare_output_handback_1.txt`). On the final bytes, the run of record's inventory and
  the subagent's own inventory rerun after its documentation correction (`../subagent/phase2/inventory_out_3.txt`,
  of the same size and sha256 as `../subagent/phase1/inventory_out_2.txt`) hold 33 kernel names each: the same set,
  with the same kind and the same defining module for each of the 33
  (`step_outputs/inventory_compare_output_record.txt`). By module and kind of name: `LastVisit` 3 public declared, 6
  private declared, 6 private generated; `SupportArcs` 1 public declared, 9 private declared, 8 private generated.
- **Sources.** The check built a snapshot of 191 source files: the two new modules and their import closure inside
  `TurmiteLean` (`manifests/snapshot.sha256`); 191 modules were compiled afresh (191 objects). The two snapshot
  files of this milestone: `LastVisit.lean`, sha256
  `c049bbe4db88ad0778b0199a0bea2bc3422e2339517ec0d0900db92f9c51436c`; `SupportArcs.lean`, sha256
  `43a31aaea0f973c5846a90d5dd1991f17ee547a7fe4b6ddd6ede2fe55d9cbe33`. The session ran its comparison of the snapshot
  with the worktree (`scripts/snapshot_vs_worktree_lvs.py`) several times. Two of its outputs are kept here: the one
  taken after the run of record (2026-12-13 01:15:58 GMT,
  `step_outputs/snapshot_vs_worktree_output_after_the_run_of_record.txt`) and the last one, taken before the files
  of this milestone were last staged for placement (2026-12-13 05:41:23 GMT,
  `step_outputs/snapshot_vs_worktree_output_before_staging.txt`). In both: 191 manifest lines, 191 snapshot files
  with the manifest's digest, 191 equal to the worktree's file of the same path; 189 of the paths are tracked at the
  baseline commit and each of the 189 equals its blob there; the 2 others are the two new modules.
- **Export hash.** 27,346,880 bytes, 498,780 lines, 469,155 expression records, sha256
  `60d4d96b80aa92391effd97d3a982a8d8e2ce320f40faee4ee84501865d50858` (`manifests/exports_and_fixtures.sha256`; the
  export itself is not committed).
- **Tools.** lean4export `17da1e168bf5d41484c940e41c1f68230798ebb38d09174b564e955895279d0f`, nanoda
  `44ec7b3f2ff1af538c2da8bd3d86592995828dc396e7fecf69c786276b593968`, lean
  `1b370cfcbf44e80d1b004ab1b1ab9a4c73951f9f7c242140bcff9bc577576554`: each equals the committed manifest of the
  reviewed audit (`docs/m6_nanoda_audit_record_evidence/`), before and after the run (`manifests/tools.sha256`).

## Not checked

Nothing outside the dependency closure of the 33 roots; no executable behaviour; no stage, lap, walk or footprint is
computed anywhere in this check; the conformance examples of `../orchestrator_checks/` are not part of the export
(they are elaborated by Lean only). The check says nothing about whether a pair with the theorems' hypotheses
exists.

## Files

`configs/` the checker configurations; `controls/results.json` the control results; `coverage/` the inventories,
roots, records and defining-module tables; `logs/` each step's log and the joined module build logs; `manifests/`
the digests of the snapshot, the compiled objects, the tools, the export and the fixtures; `scripts/` the eleven
files of the chain as run for the run of record (the eight step scripts `s01` to `s08`, the module `common.py` that
they share and the two Lean programs that the steps run), their adapter, the runner, the inventory comparison, the
comparison of the snapshot with the worktree, and this README's generator with the generator of its values;
`step_outputs/` the two captured chain outputs, the comparison outputs and the values file of this README.