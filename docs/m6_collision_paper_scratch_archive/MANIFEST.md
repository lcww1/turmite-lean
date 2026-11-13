# Scratch-proof archive of the m6-collision-paper milestone

Written 2026-11-13 by the m6-frontier-history milestone (a Claude Opus 5.5 subagent at max effort, under a brief from
the orchestrating Claude Fable 5.2 session). Status: archived scratch proofs; not declarations integrated into
TurmiteLean; not imported by `All.lean`; not covered by the verifier; no theorem statement, script or existing archive
changed. The statements proved here are cited in `docs/m6_collision_paper_report.md` as [P0]–[P21] and [Q1]–[Q6]; they
remain scratch proofs, not repository theorems, and no paper deduction of that report is promoted by this archive.

Paths. REPO = `/Users/liamwelsh/Claude/turmite-lean`. SP =
`/private/tmp/claude-501/-Users-liamwelsh-Claude-Turmites/1e20a9d8-ce9f-4d83-9e75-3cf8264527d8/scratchpad`, a session
scratch directory outside the repository (not durable, which is why this archive exists). A = SP`/frontier`.

## 1. The four original proof files

Each `<name>.lean.txt` is a byte-identical copy of the original `<name>.lean`: `cmp` and sha256 against the original
and against the reviewer's fallback copy (§7), 2026-11-13 12:23:43 and again 12:26:59 GMT.

| archived copy | original name | original absolute path | lines | bytes |
|---|---|---|---|---|
| `orch_probe_ext.lean.txt` | `orch_probe_ext.lean` | SP`/review_absolute/orch_probe_ext.lean` | 606 | 31,870 |
| `own_q6.lean.txt` | `own_q6.lean` | SP`/absolute/own_q6.lean` | 803 | 42,587 |
| `correction_checks.lean.txt` | `correction_checks.lean` | SP`/absolute/correction_checks.lean` | 70 | 3,804 |
| `abs_bound.lean.txt` | `abs_bound.lean` | SP`/absolute/abs_bound.lean` | 76 | 3,422 |

| original name | sha256 (of the original and of the archived copy) |
|---|---|
| `orch_probe_ext.lean` | `c1578a69edb4c807d54e98c16fad2f8b23d9454a56822c27c4046c1e7979dfc5` |
| `own_q6.lean` | `f73d6243640b2a39ca6b142eea407ce164a41ce347a1c683e3ea3b125be5dae5` |
| `correction_checks.lean` | `dd43eff6ab2f4c5ed254539ae381b39388655771f69c11a237a6e7a7fd328f5d` |
| `abs_bound.lean` | `b2823f31372145e2202186464a056276d4f68e5fff4f3b48079e492b58101edd` |

| original name | author | proves (labels of `docs/m6_collision_paper_report.md`) |
|---|---|---|
| `orch_probe_ext.lean` | the orchestrating session (Fable 5.2) | [P0] (scratch def `delta`), [P1]–[P21]; `OrchProbe` |
| `own_q6.lean` | the collision-paper agent (lines 607–803) | §2's prefix + [Q3]–[Q6]; `CollisionPaperAdditions` |
| `correction_checks.lean` | the collision-paper agent | [Q1], [Q2]; namespace `CorrectionScratch` |
| `abs_bound.lean` | the collision-paper agent | the blind absolute-bound check (cf. [P1], [P2]); `AbsBoundScratch` |

The collision-paper agent: the m6-collision-paper milestone's Claude Opus 5.5 subagent at max effort (its clock is
SP`/absolute/clock.txt`, its run table SP`/absolute/rounds.txt`). Recorded original runs (`lake env lean`, 2026-11-13,
GMT):
- `orch_probe_ext.lean`: sections A–F first complete run exit 0 at 09:37:37–09:37:38; section G run exit 0 at
  10:08:36–10:08:39 (the orchestrating session's records, as relayed in this milestone's brief). The agent's unchanged
  copy `orch_probe_ext_copy.lean`: exit 0 at 10:47:07–10:47:08, 15 axiom lines (rounds.txt row 6).
- `own_q6.lean`: run 1, 10:55:31–10:55:35, exit 0, 19 axiom lines (rounds.txt row 11).
- `correction_checks.lean`: run 1, 10:15:27–10:15:30, exit 0, 4 axiom lines (row 3).
- `abs_bound.lean`: run 1, 10:09:18–10:09:19, exit 1 on an EARLIER text (sha256 ea16bc48…; `Cell` auto-bound); run 2,
  10:09:46–10:09:47, exit 0 on the archived text (rows 1, 2).

## 2. The prefix fact (verified 2026-11-13 12:23:58 GMT)

The first 606 lines, equivalently the first 31,870 bytes, of `own_q6.lean` are byte-identical to the whole of
`orch_probe_ext.lean` (`head -n 606` and `head -c 31870` of `own_q6.lean`, each `cmp`-identical to it). So `own_q6.lean`
is the orchestrating session's proof file followed by the agent's sections H (`CollisionPaperAdditions`: [Q3]–[Q5] and
helpers) and I ([Q6]), its lines 607–803. Attribution follows the split.

## 3. Generated conformance checks (`generated/`): NOT original proof files

| file | what it is |
|---|---|
| `generated/make_conformance3.py.txt` | the generator (the orchestrating session's; sha256 `1618915a…5e98`) |
| `generated/conformance_P_Q3_Q6.lean.txt` | `own_q6.lean` verbatim, [P0] as a def, `example`s: [P1]–[P21], [Q3]–[Q6] |
| `generated/conformance_Q1_Q2.lean.txt` | `correction_checks.lean` verbatim, then an `example` for each of [Q1], [Q2] |
| `generated/conformance_*.compile.txt` | their fresh `lake env lean` outputs (§6) |

Inputs: REPORT = `docs/m6_collision_paper_report.md` as committed at d454abe8 (480 lines, 36,228 bytes, sha256
`ab6800cc788579c8500d170a43aaa9b8b80a69f784117ab3099a6cb2cff2884e`; the text before the corrections appended by the
m6-frontier-history milestone), and the base proof files of §1. They show only that each statement text of that report's
Appendix B elaborates as the type of the named theorem of the base proof file ([P0]: as a scratch definition). They
prove nothing new. Generator arguments: `REPORT own_q6.lean OUT CollisionReportConformance yes 'P\d+=OrchProbe'
'Q[3-6]=CollisionPaperAdditions'` and `REPORT correction_checks.lean OUT CollisionReportConformanceQ12 no
'Q[12]=CorrectionScratch'`.

## 4. Other conformance and control files, deliberately NOT archived

- The agent's SP`/absolute/conformance_P1_P21.lean` (742 lines, sha256 `0ec52616…`), `q_conformance.lean` (921 lines,
  `dc4f918c…`) and `negative_controls.lean` (671 lines, `50e7bb02…`): its own conformance runs of the same statements
  (re-done by §3), and nine negative controls designed to FAIL to elaborate (exit 1, nine `Type mismatch`). A failed
  control shows a statement mismatch only, nothing about truth.
- The orchestrating session's `final_conf_*.lean` (its own conformance runs; not inspected by this milestone).
- The reviewer's `ReviewConformance.lean` (1,074 lines, sha256 `f3ae12c0…`) in the fallback directory of §7.

## 5. Repository baseline, toolchain, imports

- Baseline: d454abe86c9102e3fa72920211f46f99c97f883f. The proofs were first compiled against
  0f4f11ac36868b430ac7126392c195f335835ca8; `git diff --name-only` between the two lists only
  `docs/m6_collision_paper_instruction_verbatim.md`, `docs/m6_collision_paper_report.md` and
  `docs/m6_confined_duration_report.md`: they differ in documents only.
- `lean-toolchain`: `leanprover/lean4:v4.34.1`. `lake env lean --version` and `lake --version` print:
```text
Lean (version 4.34.1, arm64-apple-darwin24.6.0, commit 5045d0056413266e57c625dcd7c365b10e377c52, Release)
Lake version 5.0.0-src+5045d00 (Lean version 4.34.1)
```
- Imports: `orch_probe_ext.lean`, `own_q6.lean`: `import TurmiteLean.Parity.All`; `correction_checks.lean`:
  `import TurmiteLean.Parity.CornerExcludedDuration`; `abs_bound.lean`:
  `import TurmiteLean.Parity.EqualVisitedDuration`.
- Compiling needs the compiled library of the baseline (REPO`/.lake/build`, present locally and used as is). A fresh
  clone needs `lake build` first; it was NOT run by this milestone.

## 6. Reproduction and the fresh run

Generic, from the archive (W any scratch directory OUTSIDE the repository; the `.lean` names are restored there):
```sh
D=/Users/liamwelsh/Claude/turmite-lean/docs/m6_collision_paper_scratch_archive; W=/path/outside/the/repository
(cd "$D" && shasum -a 256 -c SHA256SUMS.txt)
mkdir -p "$W"; for f in orch_probe_ext own_q6 correction_checks abs_bound; do cp "$D/$f.lean.txt" "$W/$f.lean"; done
cd /Users/liamwelsh/Claude/turmite-lean && for f in orch_probe_ext own_q6 correction_checks abs_bound; do
  lake env lean "$W/$f.lean" > "$W/$f.compile.txt" 2>&1; echo "$f exit $?"; cmp "$W/$f.compile.txt" "$D/$f.compile.txt"
done
cp "$D/generated/make_conformance3.py.txt" "$W/make_conformance3.py"
git -C /Users/liamwelsh/Claude/turmite-lean show \
  d454abe86c9102e3fa72920211f46f99c97f883f:docs/m6_collision_paper_report.md > "$W/report.md"
python3 -I "$W/make_conformance3.py" "$W/report.md" "$W/own_q6.lean" "$W/conformance_P_Q3_Q6.lean" \
  CollisionReportConformance yes 'P\d+=OrchProbe' 'Q[3-6]=CollisionPaperAdditions'
python3 -I "$W/make_conformance3.py" "$W/report.md" "$W/correction_checks.lean" "$W/conformance_Q1_Q2.lean" \
  CollisionReportConformanceQ12 no 'Q[12]=CorrectionScratch'
cmp "$W/conformance_P_Q3_Q6.lean" "$D/generated/conformance_P_Q3_Q6.lean.txt"
cmp "$W/conformance_Q1_Q2.lean" "$D/generated/conformance_Q1_Q2.lean.txt"
cd /Users/liamwelsh/Claude/turmite-lean && lake env lean "$W/conformance_P_Q3_Q6.lean"
lake env lean "$W/conformance_Q1_Q2.lean"
```
Actually run here (2026-11-13; the four originals copied under their `.lean` names into A`/archive_build`, sha256
re-verified there at 12:23:58; the generator and its outputs in A`/tools`, A`/gen_build`):
```sh
cd /Users/liamwelsh/Claude/turmite-lean && for f in orch_probe_ext own_q6 correction_checks abs_bound; do
  lake env lean $A/archive_build/$f.lean > $A/archive_build/$f.compile.txt 2>&1; done   # exit codes recorded per file
cd $A && python3 -I tools/make_conformance3.py $REPORT $A/archive_build/own_q6.lean \
  $A/gen_build/conformance_P_Q3_Q6.lean CollisionReportConformance yes 'P\d+=OrchProbe' 'Q[3-6]=CollisionPaperAdditions'
cd $A && python3 -I tools/make_conformance3.py $REPORT $A/archive_build/correction_checks.lean \
  $A/gen_build/conformance_Q1_Q2.lean CollisionReportConformanceQ12 no 'Q[12]=CorrectionScratch'
cd /Users/liamwelsh/Claude/turmite-lean && for f in conformance_P_Q3_Q6 conformance_Q1_Q2; do
  lake env lean $A/gen_build/$f.lean > $A/gen_build/$f.compile.txt 2>&1; done
```
with REPORT = REPO`/docs/m6_collision_paper_report.md`, then unmodified (sha256 `ab6800cc…884e`, equal to the blob at
d454abe8). Fresh run (UTC); no diagnostic line in any output; every axiom list within {`propext`, `Classical.choice`,
`Quot.sound`}:

| output | start | end | exit | axiom lines |
|---|---|---|---|---|
| `orch_probe_ext.compile.txt` | 12:24:09 | 12:24:13 | 0 | 15 |
| `own_q6.compile.txt` | 12:24:13 | 12:24:14 | 0 | 19 |
| `correction_checks.compile.txt` | 12:24:14 | 12:24:14 | 0 | 4 |
| `abs_bound.compile.txt` | 12:24:14 | 12:24:15 | 0 | 6 |
| `generated/conformance_P_Q3_Q6.compile.txt` | 12:24:51 | 12:24:52 | 0 | 44 |
| `generated/conformance_Q1_Q2.compile.txt` | 12:24:52 | 12:24:52 | 0 | 6 |

| output | sha256 |
|---|---|
| `orch_probe_ext.compile.txt` | `3afae6ec8eb9ac37a6682dd2e25db17ba2ee178dd901696dfc567675b7925cee` |
| `own_q6.compile.txt` | `189b98d4e59752bdc2e2e643d864da054f838097405168e0fc83985a58dbf1d9` |
| `correction_checks.compile.txt` | `07abbd581ba56e43382fac996895427345e59c483147703287a801b68cecd3b7` |
| `abs_bound.compile.txt` | `094b01a443b6966da0d2113d9fcd03ef7b3e805a1da3ed395992530d15bb15c6` |
| `generated/conformance_P_Q3_Q6.compile.txt` | `418ed46d1acdc26d3a7e2d36cbb76726304c9f5b424ebc1c138db0977ccb5ccd` |
| `generated/conformance_Q1_Q2.compile.txt` | `a21a0b70ce5e0e2ad169d4f653cdfd45c85543c647f39fced151a21c8cc80182` |

## 7. The reviewer's fallback copies

RV`/m6-collision-paper-d454abe/`, with RV =
`/Users/liamwelsh/.codex/.chatgpt-projects/g-p-6aa1d9fc87ec819199c31c61ad8dda92/review-artifacts`,
holds `manifest.json`, `validation.json`, the four `.lean` copies and its own `ReviewConformance.lean`. Its four copies
are `cmp`-identical and sha256-equal to the originals and to the archived `.lean.txt`; its four `<name>.lean.log` files
are `cmp`-identical to the fresh outputs of §6 (checked 2026-11-13 12:27:58 GMT).

## 8. Checksums

`SHA256SUMS.txt` lists every other file of this archive (relative paths); check it with `shasum -a 256 -c
SHA256SUMS.txt` from inside this directory.
