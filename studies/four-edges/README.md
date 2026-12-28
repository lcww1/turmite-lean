# Four unbounded directions for LRRRRRRLLLLLRRLR

**Computer-assisted proof from blank.** The pure Lean program [Direct.test](Direct.lean) returned [true](run-verified/computed.txt) in a compiled run through move 99,999,040,109. The Lean kernel verifies that acceptance implies indefinite expansion on all four sides, permanent departure from each fixed finite set and exclusion of every eventual translation of the head path with positive period and nonzero displacement. **The value of the Boolean is external to the kernel.** A complete kernel evaluation from blank remains open.

[Literal word](Analysis.lean) · [Walk](TurmiteLean/Highways/WordWalker.lean) · [Soundness and timetable](Sound.lean) · [Consequences](Conclusions.lean) · [Axioms](axioms.txt)

## What the walk does

Start at (0,0) facing north with all symbols zero. East and north are positive. Read the old symbol, turn according to the corresponding letter starting at zero, write its successor modulo 16 and move one step. Time counts completed moves. The program takes no path, saved board or supplied entrance as input.

The reference circuit begins at move 99,998,249,179 and takes 790,930 steps. Each subsequent circuit takes 16 additional steps. For j = 0, 1, … the [start time](EdgeStudy.lean) is

    T(j) = 99,998,249,179 + 790,922 j + 8 j².

In the half-open interval from T(j) to T(j+1) each direction sets exactly one strict record. [Sole](Times.lean) compares the record with all previous times and rules out a second record in the same circuit.

| Direction | Coordinate | Offset from T(j) |
|---|---|---|
| East | x = 49,429 + j | 115,862 |
| North | y = 49,419 + j | 350,215 + 4 j |
| West | x = −49,443 − j | 511,410 + 8 j |
| South | y = −49,417 − j | 748,459 + 12 j |

An eventual translation cannot keep setting opposite records. A separate [moving-band argument](Laws.lean) proves permanent departure from any prescribed finite list of sites. [First returns](Conclusions.lean) with nonzero final read can occur arbitrarily late, with arbitrarily large duration and radius together. Their base sites may vary.

## Where computation ends

1. [Blank.lean](Blank.lean) runs `test 4886402482`. This is the byte count for a zero-filled tape with two cells per byte. The first stage checks the earlier bounding box and four prior extremes. The second follows the reference circuit and checks its colour relationships, poses and record times.
2. [Codec](Codec.lean), [Board](Board.lean), [History](History.lean) and [ExactTrace](ExactTrace.lean) relate the finite representation to the unbounded literal walk. In namespace `TurmiteLean.Highways.Islands.Edge.Direct` the kernel proves `sound (ok : test bytes = true) : finiteTest ∧ Measurements`.
3. The [finite test](EdgeStudy.lean) supplies the expansion certificate. [Strip transport](Block.lean) and [iteration](Fronts.lean) extend the circuit by inserting repeated passages. [Direct.exact_times](Sound.lean), [Direct.no_highway and Direct.permanent_departure](Conclusions.lean) use only the same acceptance hypothesis. The [axiom audit](Audit.lean) checks the implications. It cannot verify the value supplied to them.

## Reproduce

From this directory with Git, Python 3.10+, elan and a 64-bit Lean 4.34.1 installation, run

```sh
python3 -B check.py
python3 -B check.py --full
```

The first command checks the original program source digests, builds the project, compares 13 axiom reports and replays the local modules with leanchecker. The second repeats those checks and runs the full calculation from blank. Run the second alone for both stages. To run just the executable after a build use `.lake/build/bin/blank 4886402482`. A second argument selects a prefix diagnostic and does not evaluate the acceptance test.

The recorded 26 December 2026 run on an Apple M5 Pro took about 35 minutes and peaked at about 9.8 GB resident memory. Allow additional memory for the system. [Timing](run-verified/time.txt) · [Resource use](run-verified/stats.txt) · [Original executable and source digests](run-verified/program.sha256). The original executable hash identifies that build. It may differ across checkouts and toolchains. The checker compares [all 83 original Lean source files](run-verified/sources.sha256) with their archived digests. The additional audit and conclusion modules do not feed the executable. The full check compares the new executable output with the recorded result.

This evidence relies on one full execution. It trusts the Lean 4.34.1 compiler, its C backend, the C compiler, runtime and hardware for that computation. The historical command was `.lake/build/bin/blank 4886402482`. [Reader.lean](Reader.lean) also defines a file reader. The executable’s acceptance calculation never invokes it.

## Provenance

Liam Welsh, working with OpenAI Codex. The 26 December study supplies the proof modules, program and archived observation. This edition retains the transitive source dependencies of Sound and Blank, the licence and four records from that run. It adds the direct consequences, build targets, audit and replay wrapper. The separate work on kernel certificates for successive pieces of the finite computation is independent of this release. [MIT licence](LICENSE) · [Reuse](../../REUSE.md)
