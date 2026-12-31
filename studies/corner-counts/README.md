# Exact local colour counts for even dilations of generalised Langton’s ants

[Read the paper](PAPER.md) · [Inspect the 296 records](checks/records296.csv) · [See the main Lean theorems](Corner/Count.lean) · [Check the axiom reports](data/axioms.txt)

The [corner experiment in *slow-ants*](https://github.com/rayhandestian/slow-ants/blob/61343926361fb79d435f2beccc10117af84f2507/docs/mirror.md#L264-L302) found 296 distinct records for `RRRRRRRRLLLL` where the mirror count allowed 524. A record consists of the heading and the four pre-move colour indices around the starting corner. The missing 228 never appear. All 296 occur before time 29,680.

This companion to [exact lap repetition](../even-dilation/THEOREM.md) uses the within-lap board formula. A signed crossing count restricts which local visits can occur. A finite replay then proves that the walk realises every surviving record.

## Reproduce the study

From the repository root, with Python 3.9 or later, a C++17 compiler and [Lean 4.34.1](../../lean-toolchain) including Lake and `leanchecker`, run

```sh
python3 -B studies/corner-counts/replay.py
```

To keep the logs and build files, give the script a new directory outside the checkout.

```sh
python3 -B studies/corner-counts/replay.py ../corner-replay
```

The [entry point](replay.py) checks the [59 approved inputs](checks/INPUTS.sha256) and assembles them in an empty workspace. It reads the 27 imported project modules from [TurmiteLean](../../TurmiteLean/) and the earlier study from [even-dilation](../even-dilation/). The manifest retains the paths of the standalone review project. The code in [checks/replay.py](checks/replay.py) runs inside the assembled workspace. The [workflow](../../.github/workflows/corner_counts.yml) runs the same check on GitHub.

1. The [checkpoint generator](checks/generate.py) proposes values for both short base walks. Lean verifies every block by kernel reduction. The generator contributes no proof assumption.
2. The separate Lake build checks the 52-module project and audits 476 named declarations in the new modules, including 276 theorem entries. That total includes the generated block certificates. A fresh kernel replay checks the root and all imports. The audit permits only `propext`, `Classical.choice` and `Quot.sound`.
3. [check.py](checks/check.py) reproduces [1,080 first-lap witnesses](checks/first-laps.csv), compares 33 complete sets with the [direct C++ walker](checks/direct.cpp), and checks 1,512 finite catalogue counts against the appendix. These last comparisons are arithmetic checks. The [expected results](checks/results.txt) distinguish them from trajectory runs.
4. [article.py](checks/article.py) independently steps the base and doubled rules. It checks the worked examples, all 296 first appearances and the reduction of 348 rows to 296 distinct records. [Table and results](data/article.txt)

## Proof guide

The [literal rule and observable](Corner/Catalogue.lean) specify the heading, cell order and pre-move convention. In Lean, `seed` denotes `RRL`. Doubling it gives the base `RRRRLL`, and multiplying each run by four gives the twelve-letter rule in the main theorem.

| Question | Lean development |
|---|---|
| Which side of the mirror contains each step? | [HalfLap](Corner/HalfLap.lean) proves the reflection identities and separation of the halves. |
| Why do four apparent records disappear? | [Plane](Corner/Plane.lean) proves the signed ray identity and `westForcesSouth`. |
| What can a single lap contribute? | [Visits](Corner/Visits.lean), [Profile](Corner/Profile.lean) and [Catalogue](Corner/Catalogue.lean) prove the visit restrictions, row formulas and general upper bound. |
| Why does a finite replay suffice? | [Replay](Corner/Replay.lean), [History](Corner/History.lean) and [Coverage](Corner/Coverage.lean) prove agreement with the unbounded walker and the coverage test for base lengths greater than two and at most eight. |
| Which families have exact sets? | [SeedRun](Corner/SeedRun.lean) and [ShortRun](Corner/ShortRun.lean) supply the kernel-checked blocks. [Count](Corner/Count.lean) proves `sixAll` and `fourAll` for every positive multiplier, and `exactly296`, `exactly130` and `exactly201`. |
| What if coverage fails? | [Linear](Corner/Linear.lean) proves linear growth of the number of records in the multiplier for every even-run starting phase. |

For the double of `RRLLLL`, [Examples](Corner/Examples.lean) proves the upper bound of 284. The lower bound and the first-appearance times in the paper are computational results. The closed forms in the appendix have a paper proof. The main Lean theorems do not depend on those formulas.

## Review and approval

Liam Welsh’s TurmiteLean programme supplied the earlier research. Codex developed the companion argument, wrote the manuscript and formalised the proofs. The [paper](PAPER.md#sources-and-contributions) credits rayhandestian’s *slow-ants* for the motivating measurements and mirror analysis.

Claude Code and Google Gemini independently read the preliminary argument. Their suggestions led to the explicit symmetry induction, the signed crossing argument, the westward suffix calculation, and separate base and expanded replays. Both then reviewed Draft 2 in separate sessions using the same manuscript, selected Lean sources and numerical evidence. Neither saw the other’s report. Both found the mathematics sound.

The final clarifications specify when the south row occurs, which indices are subtracted in the appendix and where the formal coverage test applies. The comparison table distinguishes the computational lower bound of 284 from the three fully formal counts. Both reviewers checked the revised wording and found no blocking issue. Their reviews were readings of the supplied material. The executable checks are documented above.

Liam Welsh reviewed Draft 2 and approved it for publication on 31 December 2026.

[Reuse and attribution](../../REUSE.md)
