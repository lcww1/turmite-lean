# The LRRLRLLR highway in Lean

A literal eight-colour ant has a translating path of least period **1,580 moves**, with displacement **(8, −8)**. Two finite launches establish this unconditionally. The first uses 117 nonzero cells at the detection pose. The second uses 122 nonzero cells two moves before the first complete translating event.

**The attribution to the blank orbit is conditional.** Lean proves what follows from the supplied local fields and checks both finite launch trajectories. The measured three-trillion-step approach is external numerical evidence. No theorem here assumes that the entire board translates.

[Main results](Results.lean) · [Detection theorem](Checkpoint.lean) · [Entrance projection](entrance.json) · [Detection projection](zone.csv) · [Upstream proof log](upstream.log)

## From the entrance

Measure time in physical moves. The head at time t reads before departing, turns left or right according to the old colour, increments the departure cell modulo eight and moves one unit. Initially it faces north at the origin. Positive x is east and positive y is north.

The entrance projection is at **3,623,949,267,461**. The head at (1,705, −13,734) faces east and reads 7. It moves south, reads 3 and moves east. Both exceptional cells lie strictly west of every later read. The following onsets hold under the colour conditions in [Gate](Entrance.lean).

| Observable | First permanent match | Position | Incoming heading | Read |
|---|---:|---|---|---:|
| Position | 3,623,949,267,462 | (1,705, −13,735) | South | 3 |
| Position and heading | 3,623,949,267,463 | (1,706, −13,735) | East | 1 |
| Position, heading and old colour | 3,623,949,267,463 | (1,706, −13,735) | East | 1 |

[Onset](Onset.lean) excludes an earlier start for **every positive translating lag**. At the entrance, 1,580 moves later the head is at (1,713, −13,744), two cells south of the translated position. One step later the positions agree, but the translated heading would be south and the observed heading is north. The old colours are 3 and 1. A putative earlier lag would carry both endpoints of a failed comparison into the matched tail, which is impossible.

The [least-period proof](Rigidity.lean) works even with the horizontal coordinate alone. If an eventual translation has lag p and horizontal displacement a then 1,580a = 8p, by iterating the two translations to a common time. This requires 395 to divide p. Every remaining nonzero residue modulo 1,580 gives residue 790 after either one or two repetitions. A half period would then have horizontal displacement 4. The verified half period advances 19 at the early phase and 11 at detection. The vector theorem gives exactly (1,580k, 8k, −8k) for some positive integer k for any positional translating lag and its displacement.

## Head and area at later clocks

[Results](Results.lean) states separately the hypotheses for head observations and area. The old colour determines the write and outgoing heading. Area counts distinct head positions from time zero through the specified time, including the current head. At every time from 3,623,949,267,463 onward, the next 1,580 moves add exactly 196 sites.

| Physical moves | Head | Heading | Old colour | Inclusive area |
|---:|---|---|---:|---:|
| 3,623,952,824,064 | (19,720, −31,748) | South | 0 | 623,826,625 |
| 4,000,000,000,000 | (1,904,056,062, −1,904,068,082) | North | 1 | 47,272,716,825 |
| 8,000,000,000,000 | (22,157,220,616, −22,157,232,638) | North | 2 | 543,475,248,449 |

The area hypotheses include the prior-departure flags on the relevant rays and the recorded total of **623,385,418 distinct prior departure sites** at the entrance. [History](History.lean) proves that counting first departures through the terminal time gives the cardinality of the physical visited set. [Frames](Frames.lean) reduces each late sample to completed cycles and a short prefix. A prepared finite field reproduces the motion independently of the historical total.

## Two witnesses and their scope

- [The detection witness](Literal.lean) checks the archived pose and the 337-site forward mask derived from the 323 departure sites of one cycle. The source is [zone.csv](zone.csv). The code is zero before a first departure, otherwise 1 through 8 with the colour given by its residue modulo eight. The 127 previously departed sites include ten at colour zero. In the blank-orbit theorem [Entry](Checkpoint.lean) requires the listed colours, the head pose and a virgin colour field east of x = 19,736 or south of y = −31,756. The recorded history conditions are needed only for area.
- [The entrance witness](Early.lean) uses [entrance.json](entrance.json) from the independent numerical reconstruction. Its 132 stored codes contain ten visited zeros. After the two exceptional moves, 130 stored codes remain relevant. The 326 distinct departures of the first full period generate a 337-site mask inside the checked panel, including eleven additional forward cells. [Gate](Entrance.lean) requires agreement on the two exceptional reads and on **all forward translates** of the mask, with zero colour there wherever the projection has no entry. The historical interpretation of zero is a separate condition named `OldMask`. The theorem allows arbitrary values elsewhere.

[Support](Support.lean) verifies the finite supports and mask counts. [Panel](Panel.lean) checks each packed step with an explicit no-carry bound. [Reset](Reset.lean) checks the shift of colours and departure flags on the forward mask. A ray past the east or south boundary stays outside forever. [Runway](Runway.lean) transports equality to each translated read, closes one full period and iterates the resulting implication. Only sites in the forward zone enter this argument.

## Reproduction

Use Bash, Python 3.10 or later with assertions enabled, and Lean 4.34.1 with its standard library and `leanchecker`. Supply a new output directory for each run.

```sh
bash build.sh /path/to/new-standalone
bash build.sh /path/to/new-upstream /path/to/turmite-lean
```

The first command uses the compact [physical model](Physical.lean). The second reads commit `b778a82591a37b917489a9938c323fc2fde68c0d` from a local Git checkout and substitutes the original [WordWalker import](https://github.com/lcww1/turmite-lean/blob/b778a82591a37b917489a9938c323fc2fde68c0d/TurmiteLean/Highways/WordWalker.lean) in a scratch copy. It builds the 27 upstream modules needed for that import. The checkout stays untouched. Both modes regenerate the two numeric Lean modules in memory, compile 14 study modules and replay them with `leanchecker`. On the research mini, use the installed job launcher and declare the new output directory.

[Standalone log](standalone.log) and [upstream log](upstream.log) include local memory supervision. In both builds all 46 reported axiom lists contain only the usual subset of `propext`, `Classical.choice` and `Quot.sound`. No compiled object files are needed.

The archived checkpoint itself is unnecessary for the formal build. To repeat its [streaming extraction](extract.py), install libzstd and use the original native SW12-1 file with SHA-256 `53996ef0104c73e9abadd6a7ea55c443533cddb7db1170be1a5694abbc58f4e7`. Use a new CSV destination.

```sh
python3 -B extract.py /path/to/LRRLRLLR.zstblocks /path/to/new-zone.csv
cmp zone.csv /path/to/new-zone.csv
```

The extractor checks the header, CRC, SHA-256 and complete prior-departure population while retaining just a local patch. [Extraction record](extraction.log) gives the observed counts. Reproducing the earlier entrance from the longer numerical history is a separate check.
