# Verification and scope

Work from a clean extraction of Study. Python 3 is sufficient for the archived numeric checks. Keep assertions enabled throughout. The following commands take the pinned predecessor from GitHub, check the archive and recompute the tables and crossing. A local checkout at the same commit works too.

```sh
git clone https://github.com/lcww1/turmite-lean.git ../baseline
git -C ../baseline checkout --detach f04080c2d499fcbd7c41d5228011400d263193bc
shasum -a 256 -c SHA256SUMS
bash src/review.sh ../baseline
python3 -B src/forecast28.py ../baseline | cmp - forecast28.txt
```

[Saved output](evidence/review.txt). The portable checks validate the retained evidence. They do not regenerate the full 36 trillion additional physical moves. Checkpoint files are little-endian. The two words use the same physical orientation and different board dimensions.

## LLRRL

The extension from 12 to 24 trillion moves comprised 175 groups and 715,256 blocks of at most 2²⁴ moves. A CPU continuation supplied starts, a scalar block replay recomputed the sparse history, and Vulkan compared block endpoints and totals. [GPU transcript](evidence/twentyfour/radeon.txt) · [Terminal fingerprint](evidence/twentyfour/finalcheck.csv) · [Golly result](evidence/twentyfour/golly.txt).

The sparse file heights.csv.gz stores positive differences in move and home number followed by a peak height. The known floor in [walk.cpp](src/walk.cpp) bounds which small peaks could have gone unrecorded. The decision script cuts off each height separately and never counts the current trip. For the retained pre-read tests the required counts are all exact. The broader saturation tests use lower bounds. A pass at a sufficient stopping date is not necessarily the earliest possible pass.

For a separate blank replay of the trip that needed two later peak-27 trips, allow 11,307,596,598 scalar moves.

```sh
c++ -O3 -std=c++20 src/recovery.cpp -o recovery
./recovery > actual.txt
cmp actual.txt evidence/recovery.txt
```

## LRRLL

The 24-to-48-trillion extension comprised 5,588 groups and 22,888,184 blocks of at most 2²⁰ moves. The Ryzen CPU generated block starts. AMD Vulkan and Apple Metal replayed the blocks from these common starts. [Matching files](evidence/metal-agreement.txt) lists the common outputs. Timings are removed only for the replay transcript. Neither GPU transcript is an independent blank-to-end run. The final state and layer histories agree. See the [small replay](LAYER27.md) for the independent bracket checks. Golly matched the last block of 622,592 moves [at the endpoint](evidence/lrrll/golly.txt).

The optional Golly verification uses a separate copy of the frozen Golly 5.0 bridge with src/bridge.py, generate_rule.py and rule_tree.py, a writable rules directory and the pinned bgolly binary. Pass `--bridge /absolute/path/to/scratch` to `src/golly.py` with `--layer`, `--finish LLRRL` or `--finish LRRLL`. Without that option it checks the scalar fingerprints only. All Golly comparisons concern the head and nonzero cells.

## Lean

The [public predecessor](https://github.com/lcww1/turmite-lean/tree/f04080c2d499fcbd7c41d5228011400d263193bc/studies/shared-height) fixes the model and import tree. Lean 4.37.0 compiled the extension using the previously checked dependencies. Each of the 3,049 new modules was also replayed with leanchecker. The 2,943 transition modules cover 12,405,772 to 38,724,000, with checked links to the blank state. Theorems with concrete data use kernel reduction. The Python generator supplies candidate states. A proof of a transition and its connection to the preceding state is required in Lean. [Order](proof/src/full-order) · [Audit](proof/audit.txt) · [Axiom reports](proof/reports).

The convenience rebuild script sets up an isolated dependency tree using the previous study's builder. It is a long serial route to the same modules. The completed run used concurrent Lean invocations followed by dependency-ordered joins and individual kernel replay. The full serial wrapper has not been timed or rerun end-to-end. Allow ample disk space for Miller, Mathlib, the predecessor and the new compiled files.

```sh
python3 -B src/rebuild-later.py ../baseline
```

The transition sources and interval bounds are already supplied. To check regeneration, copy the proof directory elsewhere and run `python3 -B src/generate.py` followed by `python3 -B src/assemble.py` in that copy. The files differ in purpose. [ReachMore3](proof/src/ReachMore3.lean) proves the finite result and fixed starts. [OpeningEnd](proof/src/OpeningEnd.lean) characterises the exceptions and handles the new starting horizon. [Birth](proof/src/Birth.lean) and [BeforeRead](proof/src/BeforeRead.lean) use pre-move data. [Cleared20](proof/src/Cleared20.lean) and [Landing](proof/src/Landing.lean) concern distinct conditional implications.

## Physical run sources

The raw CPU and GPU run sources are included for inspection. To reconstruct at scale use fresh run directories with the predecessor’s studies/shared-height directory at original/study. The CPU extension and subsequent audits write checkpoints throughout the run. Never run them over this archive.

- LLRRL uses `edge.cpp` for work/continuation, `continue.sh` for the walk and `audit-24.sh` for CPU and GPU replay. The Vulkan test binary is built from test.cpp and test.comp. The latter compiles to work/radeon/bin/step.spv. `profile_input.py` reconstitutes the previous sparse peaks. The audit appends the new peaks in order.
- LRRLL uses `cpu.sh`, `vk.sh` and `metal.sh`, with BASE pointing to the pinned shared-height directory. Vulkan uses bin/gpu built from vulkan.cpp and bin/step.spv from step.comp. Metal reads the same CPU starts via UPSTREAM. The compressed raw starts are retained separately. Checkpoint and transcript files suffice for the small replays above.
