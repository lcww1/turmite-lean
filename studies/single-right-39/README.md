# The least period at length 39

Liam Welsh (lcww1) · 29 December 2026 · Lean formalisation prepared with OpenAI Codex

**From blank, the length-39 rule (37 copies of L followed by RL) has least eventual translation period 2,132.** Starting at move 6,222,103,544 the head advances by (2, −2) over every 2,132 moves. The heading and the colour read also repeat. No smaller positive lag translates the positions on any later tail. This is a sufficient entrance. The earliest possible onset is a separate question.

[Exact theorem](proofs/Checked39.lean) · [Blank-start wrapper](proofs/Case39.lean) · [Combined reduction](After39.lean) · [Verification](verification.txt) · [Axiom reports](axioms.txt)

## Is 65 the first exception?

**Open.** For the single-right word of total length n with the R in the penultimate place, the ordinary period is 56n − 52. At length 65 the proved period is 80n − 68. The [previous seven proofs](../single-right-seven/) left 19 lengths between 7 and 64. With 39 removed the remaining 18 are

> 7, 8, 10, 16, 17, 18, 19, 22, 23, 25, 28, 34, 37, 40, 54, 57, 58, 59.

In [After39](After39.lean), `least_first_iff` reduces the first-exception statement with ordinary **least** periods to these lengths. `first_iff` concerns translation at the ordinary lag. The broader `finite_iff` leaves 558 obligations including these 18. This gives 125 verified lengths out of 683 from 7 through 689. The theorem `verified` also covers every n ≥ 690 via the previous reduction. The outstanding list records proof obligations. It supplies no evidence of additional exceptions.

## From the blank start to the infinite tail

Use east and north as positive coordinates. At time zero all cells are zero, and the head is at the origin facing north. Each move reads the old colour, turns according to the word, advances the colour modulo 39 and steps one cell. At the end of the finite prefix the head is at (436, −672) facing north. The east direction in the [ledger reading](proofs/Finite39/Entrance.lean) orients the local frame. The following north direction is the physical heading.

The [generator](../single-right-seven/generate.py) uses the same compressed walker as the earlier seven lengths. It checks 158,641,408 completed right turns in 162 parts, up to 983,040 per part with inner blocks of 8,192. Only the first part starts on blank. The other 161 grids are proposed intermediate inputs. The [grouping code](../single-right-seven/Grouping.lean) assembles 21 groups and checks all intermediate endpoints. The join reaches exactly the state used in the entrance proof. The protected strip and [highway argument](../../TurmiteLean/Highways/SingleRight/Period.lean) then give the infinite tail and minimality.

The independent literal C++ replay and the compressed grid generator check the [case data](cases.csv). Neither is an assumption of the Lean theorem. The case itself has 186 modules, counting the parts, groups, entrance, join and wrapper.

## Reproduce

Use a clean checkout at the study revision with Python 3.10 or later. For the physical checks and proof builds install a C++17 compiler and elan with Lean 4.34.1. Run from the repository root with a **new** working directory for each command. The ordinary core build does not run this study.

~~~sh
s=studies/single-right-39
(cd "$s" && shasum -a 256 -c SHA256SUMS)
python3 -B "$s/verify.py"
python3 -B "$s/verify.py" --physical --sample --work length39-sample
python3 -B "$s/verify.py" --build --work length39-case
~~~

The first Python command regenerates all 186 sources and checks [their hashes](modules.csv), including the three displayed proof files. It checks the recorded object and replay lists against the module names and checks the 18 axiom reports. It runs no Lean processes. The second rebuilds the [input grids](grids.csv), checks the physical entrance and one following period against the recorded tape digest, then compiles and kernel-replays the first part. The third builds every case module from source, replays each and runs the [standalone audit](CaseAudit.lean). It needs no earlier classification objects. The complete case can take many hours serially.

### Rebuild the combined theorem

The parent library is a separate dependency for the combined reduction. First reproduce the earlier chain following the [seven-case guide](../single-right-seven/README.md#reproduce), including its linked historical revisions and `seven-joint` step. Retain the underlying dependency directories for any symlinks. The following mode trusts that local parent build. It recompiles and replays AfterSeven and then builds length 39, replays After39 and checks the [combined audit](Audit.lean).

~~~sh
ulimit -n 32768
python3 -B "$s/verify.py" --build --parent-objects seven-joint/objects --rebuilt-parent --work length39-joint
~~~

### Replay the original objects

The original objects are large and are not distributed here. Holders of the archived library can instead use the [five-case evidence](https://github.com/lcww1/turmite-lean/tree/b540e60e23b4f4d7cb036508c5cb5b643829d8e8/studies/short-sweep/decisions/single/evidence) and the seven-case register to verify all 3,621 inherited object hashes. Each library path below points to the directory containing `TurmiteLean/`. The case library alone is sufficient if both parent options are omitted.

~~~sh
python3 -B "$s/verify.py" --parent-objects /path/to/parent/library \
  --prior /path/to/five-case/evidence --replay-objects /path/to/length39/library \
  --work length39-replay
~~~

The [object register](objects.csv) pairs each recorded build with its regenerated source digest. Compiled objects can depend on the build environment. Matching a digest identifies the file. Kernel replay checks its declarations. This command replays the case and the top-level reductions, without recursively replaying the entire historical library.

## Release checks

We recovered 130 compiled parts from an interrupted run, verified the shared dependencies and all inputs, and built the remaining 32 parts, 21 groups and three final modules. We freshly checked **all 186** modules with leanchecker in [batches](replay.csv), requiring an exact match between requested and reported modules. We separately rebuilt the first part from source and reproduced the archived object digest. The standalone statement and axiom checks used the case and its shared dependencies only. The joint check used 2,466 prior objects, 1,155 objects from the seven-case extension and 186 in this case. The public commands also support a full source rebuild of the new case. The release check reused the verified historical objects.
