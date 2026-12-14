# Three exceptions proved from blank in Lean

**[14 December update](single_right_finite.md)**. Lean now proves all three exceptional periods, the entire range from 690 onwards and 45 additional ordinary cases beyond the initial [classification report](single_right_classification.md). Excluding every additional exception still requires 608 finite cases. This page records an earlier stage.

13 December 2026 · Lean 4.34.1 · [Main theorems](../TurmiteLean/Highways/SingleRight/Three.lean) · [Axiom audit](single_right_classification_audit.txt) · [Second kernel pass](single_right_classification_replay.txt)

**Lengths 65, 143 and 283 all have least period 80n − 68. Every length from 690 onwards has least period 56n − 52.** These are unconditional statements about the literal blank orbit. Lean also proves the ordinary formula throughout 250–272 and at 13, 76, 107 and 108.

**Whether the three exceptions are the only ones remains open in Lean.** The complete [computer-assisted classification](single_right_blank.md) agrees with all the new results. A fourth exception could only lie in a [list of 653 distinct lengths](single_right_blank_data/remaining.csv). The count and the reduction to this list are theorems. The 653 observations are still external. This includes 57 lengths below 65, so the claim that 65 is first still requires evidence.

## The three blank orbits

Start with the entire integer lattice at colour zero and a single north-facing head at (0,0). The literal word has n−2 Ls followed by R and L. Read the old colour, turn, increment that cell modulo n, then advance. East and north are positive. All periods and times below count physical moves.

| n | Completed right turns | Sufficient time | Least period | Drift | Excluded lag |
|---:|---:|---:|---:|---:|---:|
| [65](../TurmiteLean/Highways/SingleRight/Blank65.lean) | 8,122,307 | 535,619,822 | 5,132 | (−2, 2) | 3,588 |
| [143](../TurmiteLean/Highways/SingleRight/Checked143.lean) | 89,462,943 | 12,885,009,212 | 11,372 | (2, −2) | 7,956 |
| [283](../TurmiteLean/Highways/SingleRight/Checked283.lean) | 183,138,764 | 52,119,439,389 | 22,572 | (−2, −2) | 15,796 |

The times are convenient phases where the propagation theorem applies. The earlier [onset estimates](single_right_blank_data/exception_onsets.csv) have separate computational evidence. These proofs make no claim of earliest onset.

In the namespace `TurmiteLean.Highways.SingleRight.Blank`, Lean checks

```lean
theorem three (n : Nat) (e : n = 65 ∨ n = 143 ∨ n = 283) :
    HasPeriod (n-2) (80*n-68) ∧ ¬ StandardPath n
```

[HasPeriod](../TurmiteLean/Highways/SingleRight/Classification.lean) uses [Highway](../TurmiteLean/Highways/SingleRight/Period.lean). For all future times the head translates by the stated drift, with identical incoming heading and old colour. Leastness excludes every shorter positive positional lag at every later onset. In particular `¬ StandardPath n` excludes any translation by the ordinary lag, at any starting time and with any displacement. `no_first` excludes every rotated or translated entrance to the first family on these three blank orbits.

## The infinite range

[Blank.large](../TurmiteLean/Highways/SingleRight/BlankTail.lean) proves, for every natural k,

```lean
Highway (fun i => orbit (word (688+k)) (47448890655 + 68768320*k + i))
  (56*(690+k)-52) (-2,-2)
```

At the certified entrance the head is at (−486,−9) facing east. The symbolic replay covers 68,214,400 completed rights, followed by the left moves up to the next right.

* [AffineMachine](../TurmiteLean/Highways/SingleRight/AffineMachine.lean) packs a distance b + s·k as b + 2048s. Every legal base lies between 0 and 689. A borrowed subtraction jumps into the unused part of the digit. [AffineSweep](../TurmiteLean/Highways/SingleRight/AffineSweep.lean) proves that the four final residual checks imply the chosen number of laps fits all four corners coefficient by coefficient. Every earlier corner still has a left move available. This proves the winning corner for **every** k, including ties.
* [AffineSound](../TurmiteLean/Highways/SingleRight/AffineSound.lean) constructs the original inductive `Compression.Reached` derivation, including the physical clock. Its value at 2048 and its slope determine the whole affine clock. [AffineObserve](../TurmiteLean/Highways/SingleRight/AffineObserve.lean) bounds the infinite protected region using the western margin. It checks the entry at k = 0 and 1. The earlier [linearity proof](../TurmiteLean/Highways/SingleRight/Tail.lean) then gives every k.
* `Blank.tailCertificate` discharges the formerly external hypothesis `Compression.TailCertificate`. The proof uses the guarded symbolic trajectory throughout. Two numerical simulation endpoints alone would not justify the generalisation.

## A finite interval from two trajectories

[Blank.block250](../TurmiteLean/Highways/SingleRight/BlankInterval.lean) gives drift (2, −2) and sufficient time 876,211,556 + 3,505,556j for n = 250 + j with 0 ≤ j ≤ 22. Both endpoint machines take 3,433,600 right turns. Their winning corners must agree at each turn, including the last pending one.

For a distance or a clock D, the [interpolation proof](../TurmiteLean/Highways/SingleRight/Interpolate.lean) preserves

```text
22 D(j) = (22 − j) D(0) + j D(22).
```

This allows counters to decrease when the length increases. [PairSound](../TurmiteLean/Highways/SingleRight/PairSound.lean) proves the relation for the unbounded tape and clock after every accepted step. [IntervalObserve](../TurmiteLean/Highways/SingleRight/IntervalObserve.lean) checks the protected region and converts distances back to physical colours. The proof covers all 23 lengths using two endpoint runs.

## What remains

[Blank.finite_iff](../TurmiteLean/Highways/SingleRight/Three.lean) proves the following equivalence without any observation hypothesis.

```lean
(∀ n, 7 ≤ n → HasPeriod (n-2) (predicted n)) ↔
  (∀ n ∈ remaining, HasPeriod (n-2) (56*n-52))
```

* `Blank.failure_location` confines every possible failure to `remaining`. [Blank.remaining_count](../TurmiteLean/Highways/SingleRight/Pending.lean) and `Blank.distinct_remaining` establish its size and the absence of duplicates.
* `Blank.classification` and `Blank.iff_exception` take one explicit hypothesis, `OrdinaryObservations`. It requires each remaining literal blank orbit to match its proposed time, head, heading and tape in the protected region. It assumes no period or subsequent behaviour. The equivalent formulation above also permits proofs using other entrance phases.
* The [export script](../scripts/single_right_classification/remaining.py) checks the length column against Lean's list by kernel reduction. The right counts, clocks and periods in the CSV are copied from the computational ledger. They remain proposed targets. The remaining transients total 163,936,462,976 rights. At the observed scalar cost they would require years of single-core work and many terabytes of cached checkpoint objects with the present representation.

## Trust and reproduction

The [original machine and orbit semantics](single_right_kernel.md) are unchanged. All claims concern single-right words. They are separate from the LLRR manuscript. The validated Golly bridge covers lengths through eight, below the new runs.

The C++ programs propose starting grids for independent parts. Each Lean command submits ordinary equality proofs for blocks of at most 2,048 rights. The kernel reduces the actual computation. The [scalar joining command](../TurmiteLean/Highways/SingleRight/JoinFinite.lean) explicitly instantiates the parameters of `chain`. The kernel identifies the physical head, both stacks, clock and guards across every boundary. The first state is the literal blank tape. [Horizontal](../TurmiteLean/Highways/SingleRight/Horizontal.lean) proves that the exceptional endpoint tests cover all further columns using the widths of every stored row or the left margin. No file digest or external computation acts as a proof.

The axiom audit reports only `propext`, `Classical.choice`, `Quot.sound` or a subset. The regular build checked every generated checkpoint. A separate `leanchecker` pass covered the general proofs, joined theorem modules and the classification. The individual long checkpoint modules did not receive a second full replay. A negative control skips one right at a join and requires the kernel to reject it.

Use Lean 4.34.1 with Lake, Python 3 and a C++17 compiler. From the project root, the following quick checks build the general modules and a two-part example. The last command verifies the remaining index.

```sh
sh scripts/single_right_classification/check.sh general
sh scripts/single_right_classification/gap.sh
python3 -B scripts/single_right_classification/remaining.py
```

The following command reproduces the full set of proved results. The included scripts prepare untrusted boundary data in `.lake`, cap parallelism and reuse Lake's cache. Run this before targeting the combined theorem on a fresh checkout. The ordinary portable default build selects a short length-13 example.

```sh
JOBS=3 sh scripts/single_right_classification/check.sh all
```

The individual long selectors are `interval`, `tail`, `143` and `283`. Allow many hours and tens of gigabytes of build space. The local SingleRight Lean cache occupied about 33 GiB, plus roughly 1.3 GiB of generated inputs. The portable archive carries source and evidence only. For a repeat audit after building, run

```sh
lake env lean scripts/single_right_classification/Audit.lean
lake env leanchecker --verbose TurmiteLean.Highways.SingleRight.Three
```
