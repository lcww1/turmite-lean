# Exact lap repetition for generalised Langton’s ants with even runs

[Read Draft 4](THEOREM.md) · [Check the experiments](CHECKS.md) · [Inspect the axiom reports](data/axioms.txt)

The first three laps of `LLRR` last 4, 4 and 20 moves. Double every letter and the lengths become 4, 4, 4, 4, 20 and 20. Each traversal repeats exactly, down to the cell and heading at every step. The board scales at matching returns.

The [blank-grid theorem](EvenDilation/EvenRuns.lean) covers every nonempty word whose cyclic runs are even, including a word such as `LRRL` that starts inside a run. The [general theorem](EvenDilation/Dilation.lean) covers certified nonblank starts. For a mixed blank word whose cyclic runs are divisible by $2k$, the [phase theorem](EvenDilation/Phase.lean) decides when crossing counts agree modulo $2k$ on each current contour at every return.

## Replay

Run from the root of a full checkout with Python 3.9 or later, a C++17 compiler and Lean 4.34.1 with Lake and `leanchecker`. The version is pinned in [lean-toolchain](../../lean-toolchain). With the toolchain installed, the replay works offline.

```sh
python3 -B studies/even-dilation/replay.py
```

To retain the build, generated audit, logs and measurements, pass a new directory outside the checkout, for example

```sh
python3 -B studies/even-dilation/replay.py ../dilation-replay
```

The script never overwrites an existing output directory. Without an argument it uses temporary storage. Set `CXX` to the path of another compiler if needed. The study builds independently of the repository’s default Lake target. The [GitHub Actions workflow](../../.github/workflows/even_dilation.yml) runs this command for changes to the study, library, toolchain or workflow.

1. [Input hashes](SHA256SUMS) cover this study and its 27 imported project modules. The replay stages those sources, the ten study modules and their root in a clean Lake project. The [literal walker](../../TurmiteLean/Highways/WordWalker.lean) is unchanged from [the dependency revision](https://github.com/lcww1/turmite-lean/tree/faee473c12e16d9cf3d41d7fd2c2f8c81379405e).
2. Lake builds the import closure. [Entries.lean](checks/Entries.lean) reads the compiled environment for `EvenDilation` and its modules. It lists non-internal theorems, definitions, opaque constants and axioms with source ranges. The replay generates a `#print axioms` command for each of 236 entries, including the 163 named theorems and 12 structure projections. It checks the name, completeness and allowed dependencies of each report against `propext`, `Classical.choice` and `Quot.sound`, then compares the output with [axioms.txt](data/axioms.txt). It also runs `leanchecker --fresh -v EvenDilation`.
3. The [direct Lean trace](checks/Trace.lean), Python examples and C++ checks must reproduce all six reference files under `data/` including the audit. Every subprocess must succeed. The finite checks supply no premises to any theorem.

## Proof guide

Each name below is in `TurmiteLean.EvenDilation`, with the additional namespace `Obstruction` for the last row. [Definitions](EvenDilation/Defs.lean) use natural numbers for indices with canonical bounds and explicit modular arithmetic. A pose combines the cell and incoming heading. The current board supplies every turn.

| Paper | Lean statements | Scope |
|---|---|---|
| Blank-grid theorem | [`even_dilation`, `blank_is_ant`, `evenRuns_no_highway`, `count_mod_shifted`](EvenDilation/EvenRuns.lean) | Literal words, both pairing phases, every positive multiplier |
| §§1–3 | [`one_direction`, `contour_closes`](EvenDilation/Contours.lean) · [`even_of_two_passes`, `certificate_after`, `frozen_letter`, `rounds`](EvenDilation/Dilation.lean) | Constant background off a finite set gives closure. One lap needs only the certificate, valid indices and a closed home contour. |
| Theorem, parts 1–3 | [`laps`, `dilation`, `ant_state`, `states`, `states_at_return`](EvenDilation/Dilation.lean) | Certified board and scaled copy, including the within-lap board |
| Corollaries 1–4 | [`even_start`, `even_changes_admissible`, `uniform_start`, `exists_round`, `round_unique`, `home_iff`, `no_highway`](EvenDilation/Corollaries.lean) | Even changes, uniform starts, exact returns and exclusion of translating highways |
| Corollary 5 | [`footprint`, `footprint_sandwich`, `logBounded_transfer`](EvenDilation/Corollaries.lean) · [`evenRuns_footprint`, `evenRuns_logBounded`](EvenDilation/EvenRuns.lean) | Sets of occupied cells and transfer of logarithmic distance bounds |
| Corollary 6 | [`shares`, `shares_crossings`](EvenDilation/Corollaries.lean) · [`countPoseBound`, `countPoseBlank`, `countCornerBlank`](EvenDilation/Occupation.lean) | Matched returns, error at most $k-1$ for each pose and $4(k-1)$ for the four corner poses at scaled times |
| Corollaries 7–8 | [`count_mod`, `count_mod_even`, `count_mod_blank`, `state_mod`](EvenDilation/Corollaries.lean) | Current contours and state residues at returns |
| Corollary 9 | [`board_mirror`](EvenDilation/Mirror.lean) · [`mirror_at_return`](EvenDilation/EvenRuns.lean) | Symmetric starts |
| §6 | [`firstChange_exists`, `plain_iff`, `corrected_iff`, `bit_correction_iff`](EvenDilation/Phase.lean) | Mixed blank word with all cyclic runs divisible by $2k$. The first change index decides both tests. |
| §6 witnesses | [`shifted_count_fails`](EvenDilation/Examples.lean) · [`quarterImpossible`, `samePair`, `noFixedOffset`](EvenDilation/Obstruction.lean) | `RRLLLLRR` and `RLLLLRRR` at modulus four |

`CountsWith` asserts equality across one frozen step at every proper side. Iteration gives equality along each contour. Conversely, a side and its successor always lie on the same contour.

**On paper.** The exponent deduction uses the footprint inclusions. The torus argument concerns a different lattice. The numerical tables and the odd-run survey are finite observations. No absolute rate of growth for `LLRR` is claimed.

## Origin and review

Draft 4 extends the work described in the [sources section](THEOREM.md#8-sources-and-authorship). The 1995 recurrence theorem, earlier work in Liam Welsh’s programme and the crossing-count question in *slow-ants* are credited there. No private document is required for the proof or replay.

Claude Code produced the initial draft and formalisation. Codex prepared Draft 4, including the phase criterion, counterexample, occupation estimate and verification software. In separate sessions Claude Code and Antigravity (`agy`) read the revised paper and Lean sources without seeing one another’s reports. Both recommended minor revisions. Their comments led to more precise hypotheses, a direct bit-label statement, a blank-walker logarithmic bound and clearer measurement conventions. A second separate pass included the simulation code and replay script. It led to clearer counting conventions and an audit based on the compiled Lean environment. The reviews preceded the resulting edits and the explicit four-pose corollary. Claude Code also drafted the original, so that review shares a model family with the authoring tool. The AI reviewers read the supplied material. The local replay checks the final sources.

Liam Welsh was the sole human reviewer of Draft 4 and approved it for publication on 30 December 2026.

[Reuse and attribution](../../REUSE.md) · [MIT for original code](../../LICENSE) · [CC BY 4.0 for original research text and data](../../LICENSES/CC-BY-4.0.txt)
