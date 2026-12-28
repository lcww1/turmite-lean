# Seven blank starts in the single-right family

Write n for the total length. Start at the origin facing north on a blank grid with the [word](../../TurmiteLean/Highways/SingleRight/Moves.lean) of n − 2 left turns followed by R and L. **The least eventual translation period is 56n − 52 at seven more lengths.** Each link in the table gives the exact orbit theorem. The entrance is a sufficient number of physical moves. An earlier entrance may work too.

| Length | Entrance | Period | Displacement | Parts |
|---:|---:|---:|---:|---:|
| [20](proofs/Checked20.lean) | 3,328,326,738 | 1,068 | (−2, 2) | 169 |
| [24](proofs/Checked24.lean) | 2,722,648,391 | 1,292 | (−2, −2) | 115 |
| [26](proofs/Checked26.lean) | 3,907,239,662 | 1,404 | (−2, 2) | 153 |
| [31](proofs/Checked31.lean) | 4,465,046,678 | 1,684 | (−2, 2) | 146 |
| [43](proofs/Checked43.lean) | 5,525,001,557 | 2,356 | (2, 2) | 130 |
| [51](proofs/Checked51.lean) | 7,049,711,375 | 2,804 | (−2, −2) | 140 |
| [52](proofs/Checked52.lean) | 7,738,725,493 | 2,860 | (2, 2) | 151 |

## Is 65 the first exception?

**Open.** The [previous reduction](https://github.com/lcww1/turmite-lean/tree/b540e60e23b4f4d7cb036508c5cb5b643829d8e8/studies/short-sweep/decisions/single) left 26 lengths from 7 through 64. Removing the seven above leaves **19**.

> 7, 8, 10, 16, 17, 18, 19, 22, 23, 25, 28, 34, 37, 39, 40, 54, 57, 58, 59

[AfterSeven.lean](AfterSeven.lean) gives the exact lists and proves the following statements in the namespace `TurmiteLean.Highways.SingleRight.Blank.AfterSeven`.

* `least_first_iff` reduces the claim that 65 fails to translate at the ordinary lag and every smaller length from 7 has the ordinary **least** period to the 19 least-period claims. `first_iff` handles [translation at that lag](../../TurmiteLean/Highways/SingleRight/ClassificationCore.lean) alone.
* `finite_iff` reduces the [predicted least period](../../TurmiteLean/Highways/SingleRight/Classification.lean) at **every** length from 7 onward to the 559 listed ordinary cases. The prediction uses 80n − 68 at 65, 143 and 283. Whether these are the only exceptions remains open.
* `verified` supplies that prediction for any length at least 7 outside the list. This covers 124 of the 683 lengths from 7 through 689, plus every length from 690 on. The latter is already proved directly by [Blank.from690](../../TurmiteLean/Highways/SingleRight/BlankTail.lean#L91). `low_eq` identifies the entries below 65. Both lists have no duplicates. An outstanding length is an obligation left by this reduction. It need not be a counterexample.

## From blank to a least period

The [ledger](../../TurmiteLean/Highways/SingleRight/Ledger.lean) proposes a finite observation. [Generated parts](generate.py) evaluate the [compressed machine](../../TurmiteLean/Highways/SingleRight/QuickChunks.lean) for at most 983,040 completed rights per part, with inner blocks of 8,192. Only the first part of each case starts on blank. The next 997 input grids are proposals. [Grouping](Grouping.lean) names the endpoints, and the join checks continuity all the way from blank. An isolated part with a populated input would be insufficient.

Each entrance verifies the final grid and a protected strip, using the [horizontal test](proofs/Finite24/Entrance.lean) at 24 and 43 and the [other orientation](proofs/Finite20/Entrance.lean) at the remaining lengths. The join proves the actual observation was reached. The [highway theorem](../../TurmiteLean/Highways/SingleRight/Period.lean) gives nonzero displacement, translated positions, equal headings and equal reads every period after that entrance. No smaller positive lag translates even the positions on any later tail. The [case wrappers](proofs/Case20.lean) package those witnesses for the reduction.

## Reproduce

Use this checkout, Python 3.10 or later, C++17 for the physical checks, and elan with Lean 4.34.1 for the proofs. Run from the root of the `turmite-lean` checkout. Each `--work` path must be new. The ordinary core build does not run this study.

~~~sh
s=studies/single-right-seven
python3 -B "$s/check.py"
python3 -B "$s/check.py" --grids --literal --work seven-physical
python3 -B "$s/build.py" --sample --work seven-sample
~~~

The first command compares the case data against the ledger and checks that each reading is copied in full. It regenerates all 1,155 Lean sources in memory, checks their [source hashes](modules.csv) and compares the 21 displayed files. The second recreates the [997 proposals](grids.csv), checks all seven physical endpoints and repeats the [scalar simulation](literal.cpp) one move at a time. It compares the output with `tape_sha256` in [cases.csv](cases.csv). These hashes were checked against the [published literal tapes](https://github.com/lcww1/turmite-lean/tree/b540e60e23b4f4d7cb036508c5cb5b643829d8e8/studies/short-sweep/decisions/single/evidence/paths). The seven entrances total 34,736,699,894 physical moves and 983,917,184 completed rights. Both C++ programs and the tape hashes are outside the proof. Lean checks the proposed data against its own transition rules. Either physical check accepts `--case 20` or another listed length. The sample command builds the common machinery and checks just the first part at 20.

For a cold build of one whole case, or all seven independent cases, use one of these commands.

~~~sh
python3 -B "$s/build.py" --case 20 --work seven-one
python3 -B "$s/build.py" --work seven-all
~~~

For the combined theorem first reproduce the [previous chain](https://github.com/lcww1/turmite-lean/tree/b540e60e23b4f4d7cb036508c5cb5b643829d8e8/studies/short-sweep/decisions/single#reproduce) through 61, 38, 55, 48 and 42, retaining its dependency directories. Supply that project's verified `work/objects` root. On systems with a low file descriptor limit, raise it before loading the full chain.

~~~sh
ulimit -n 32768
python3 -B "$s/build.py" --parent-objects /path/to/previous/work/objects --work seven-joint
~~~

The previous chain links back to [NineProgress](https://github.com/lcww1/turmite-lean/tree/c4ed13bae311e7c92715c306a3c8eda235ba4492/studies/short-sweep/advance/nine/lean/TurmiteLean/Highways/SingleRight) and the [combined and frontier reductions](https://github.com/lcww1/turmite-lean/tree/c4ed13bae311e7c92715c306a3c8eda235ba4492/studies/short-sweep/advance/classification/lean/TurmiteLean/Highways/SingleRight). These supply the earlier list theorems, the reduction above the cutoff and the restriction lemma.

In standalone mode the driver copies the core and `Grouping.lean` into scratch. In joint mode it links the verified parent modules, including `Grouping`, under `objects`. In both modes the driver writes the same checked texts as the displayed proofs and the generated parts and groups under `src/TurmiteLean/Highways/SingleRight`. Lean reads the proposals from `.lake/finite-input` in scratch.

The joint command builds all seven chains again, runs `leanchecker --verbose` on each module and the combined theorem, and prints the [axiom audit](Audit.lean). Expect a long serial run. Allow over 100 GiB for the previous history and at least 60 GiB of additional scratch for these seven cases. The generated source hashes identify the input. Object hashes record the archived builds and can depend on the build environment.

## Checking archived objects

The release used archived case objects and a newly built reduction. The source rebuild above works without the original case objects. For readers retaining the campaign files, [archive.py](archive.py) takes a library root containing the prior and case modules under `TurmiteLean/`, and the [five-case evidence folder](https://github.com/lcww1/turmite-lean/tree/b540e60e23b4f4d7cb036508c5cb5b643829d8e8/studies/short-sweep/decisions/single/evidence). The archived objects and scratch grids are omitted from Git.

~~~sh
python3 -B "$s/archive.py" --objects /path/to/library --prior /path/to/evidence --work seven-replay --all
~~~

This verifies all 3,621 object hashes, replays the top-level parent and the seven chains, compiles and replays the reduction and compares the 27 axiom reports. Omitting `--all` skips the 1,155 case replays while retaining their hash checks. The release ran the case replays separately, in batches across two machines. A batch counted only after a zero exit status and a match of the complete list of module names.

## Verification record

The [case data](cases.csv) and generator come from the December 2026 campaign using the [4.34.1 sources](https://github.com/lcww1/turmite-lean/tree/d14ae5c7567d08bc5ef3bb40e6aa8a251edbf67f). The grouping helper and scalar simulator come from the previous chain. The integration uses its existing compiled parent. Replaying a module checks its new declarations with its imports in scope. A cold rebuild of the whole previous history is a separate exercise.

The integration matched all 2,466 prior objects against the [parent hashes and module receipts](https://github.com/lcww1/turmite-lean/tree/b540e60e23b4f4d7cb036508c5cb5b643829d8e8/studies/short-sweep/decisions/single/evidence) and replayed the top-level parent reduction. It checked the seven chains against the same shared dependencies. The combined theorem compiled and passed kernel replay. The [27 axiom reports](axioms.txt) use only `propext`, `Classical.choice` and `Quot.sound`.

The [replay counts](replay.csv) separate the 1,004 parts, 130 groups and seven triples of entrance, join and case modules. Each count is for a distinct module checked from its archived object with Lean 4.34.1. A [cold sample and a second check of the reduction](verification.txt) reproduced the first length-20 object hash and the complete axiom report.
