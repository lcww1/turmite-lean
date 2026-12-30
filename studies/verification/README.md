# Reproduce a result

The core uses Lean 4.34.1. The [sweeper](../sweeper/REPLAY.md) uses 4.35.0. The two logarithmic studies, LLLRR, LLRRL and the five-phase study use 4.37.0. The default checkout covers the tiling library and earlier return results. Each other study has a source revision. Use a fresh checkout for a study, since some scripts copy generated sources into it.

## Expansion certificates and discovery rates

For [LRLL with one painted cell](../prepared-lrll/), use Python 3.9+ and cached Lean 4.34.1. From the repository root run `work=$(mktemp -d) && python3 -B studies/prepared-lrll/replay.py "$work/build"`. The offline script checks 37 axiom reports and runs a fresh kernel replay. The certified seed has index 3 at (−1,0), with all other indices zero.

From the [registered checkout](https://github.com/lcww1/turmite-lean/tree/ca2aff49c8aefb2f5290f54b929ae404bc137fa5/studies/expansion) run `python3 -B studies/expansion/check.py` with Python 3.10+, elan and C++17. Lean 4.34.1 checks the squares and westward strip. Lean 4.35.0 checks the three-phase sweeper. The [study](../expansion/) lists all 50 axiom reports, the upstream pin, the long entrance replay and the trusted local cache used for that entrance in the release check. Use `--only squares` for the three discovery rates. The reflected sweeper exclusion from blank keeps its explicit entrance premise.

## Velocity and highways

From the root of the [registered checkout](https://github.com/lcww1/turmite-lean/tree/94d12aba0a4ca32bb7e81cb36a8bcba0c94ec1c2/studies/velocity) run `python3 -B studies/velocity/check.py` with Python 3.10+, Git and elan. This [study](../velocity/) uses Lean 4.37.0 and pinned Mathlib. Its separate build checks 58 axiom reports and replays 62 local modules, including the original walker, the record argument and two applications. McNamara’s proof is the mathematical reference. All local Lean inputs are in this checkout.

## LLRRL record excursions

From the [registered checkout](https://github.com/lcww1/turmite-lean/tree/fb6557c6084774b0a7cbd8317e8fe777f7702b2b/studies/record-excursions), run `python3 -B studies/record-excursions/check.py` with Python 3.10 or later, elan and Lean 4.37.0. The self-contained build checks 70 axiom reports and replays 27 modules. The [literal statement](../record-excursions/src/LiteralCuts.lean) bounds the count unconditionally and gives a conditional bound for the radius.

## LRRLL at six trillion and LLRRL completed trips

In the [pinned study](https://github.com/lcww1/turmite-lean/tree/79ce03a8a623b609d3919b1468cee03a8a09990c/studies/completed-trips), use a separate clean checkout of this repository at `396e1322c87e13c38cc2fb4b1e0bc19c77a313e3` as `$PUB`. Run `python3 -B src/verify.py "$PUB"` for the finite certificates and `python3 -B src/rebuild.py "$PUB"` for the Lean 4.37.0 theorems and 67 new axiom reports. The [reproduction guide](../completed-trips/REPRODUCE.md) includes the two physical replays and the half-trillion-move prospective check.

## LRRLL at three trillion and LLRRL return costs

Use the [pinned study](https://github.com/lcww1/turmite-lean/tree/396e1322c87e13c38cc2fb4b1e0bc19c77a313e3/studies/return-costs) with a clean separate checkout at `8ee2b19378e7b21439b6668a0e0a8c8f6eeaa109` as `$PUB`. Run `python3 -B src/verify.py "$PUB"` for the compact witnesses and `python3 -B src/rebuild.py "$PUB"` for the Lean 4.37.0 chain. The [instructions](../return-costs/REPRODUCE.md) separate kernel replay, exhaustive searches and numerical reconstruction.

## Westward records and exterior credit

From the [registered study](https://github.com/lcww1/turmite-lean/tree/8ee2b19378e7b21439b6668a0e0a8c8f6eeaa109/studies/west-returns), use a separate clean checkout of this repository at `231b437491eb9401e117a2c39a59dbdb70f7afe7` as `$PUB`. Run `python3 -B src/verify.py "$PUB"` for the witnesses and `python3 -B src/rebuild.py "$PUB"` for Lean 4.37.0 and the 20 new axiom reports. The [replay instructions](../west-returns/#reproduction) separate finite observations from the conditional proof.

## Five phases and the west edge of LRRLL

From the [pinned study](https://github.com/lcww1/turmite-lean/tree/41c63d555c02fd9a36d413032c216eb57f8af5b6/studies/five-phases) run `python3 -B src/verify.py` for the short witnesses and comparison tables. Run `python3 -B src/rebuild.py` for the Lean 4.37.0 rebuild with pinned dependencies and 22 new axiom reports. The [full numerical replay](../five-phases/REPLAY.md) requires Apple Silicon and Metal. The trillion-move observation is computational.

## LLRRL landing squares and origin cuts

At the [registered revision](https://github.com/lcww1/turmite-lean/tree/002c43bd39369be090f3bc912eab7bbbb9e14d92/studies/llrrl-crossings) run `python3 -B studies/llrrl-crossings/verify.py` from the repository root for the comparison. Run `python3 -B studies/llrrl-crossings/check.py` for the Lean 4.37.0 proof replay with pinned Miller sources and 59 axiom reports. Python 3.10+, Git and elan are required for the full check. The [proof](../llrrl-crossings/) gives a characterisation, a conditional asymptotic conclusion and a finite implication from the measured layer counts. The scripts do not regenerate the trillion moves.

## Four-sided expansion

The [four-sided study](https://github.com/lcww1/turmite-lean/tree/5d1dc1056e7c6d98a103063cb20bda9dca50b14c/studies/four-edges) uses Lean 4.34.1 and no Mathlib. From `studies/four-edges`, run `python3 -B check.py` for the proof of the implication. Use `python3 -B check.py --full` to also run the compiled entrance from blank. The full run needs about 10 GB of available memory plus system overhead. Its Boolean result is external to the kernel. The earlier 10-billion-move observation by itself does not establish expansion.

## The arbitrary-length family

From the repository root run `python3 -B studies/delayed/check.py` with Python 3.10+, Git and elan. The [study](../delayed/) uses Lean 4.37.0 and pinned Mathlib. The [proof revision](https://github.com/lcww1/turmite-lean/tree/a6182cffaedc56688d76156540d62d51bbbc6fb7/studies/delayed) includes the four required files from Josh Miller’s finite-start repository. The checker builds a new project, checks the original catalogue and its reflections, checks three longer cases in both orientations, compares [33 axiom reports](../delayed/axioms.txt) and runs leanchecker. `TurmiteLean.Highways.Delayed.finite_start` applies to both orientations, arbitrary valid finite paint and any pose. Its exact spelling hypothesis uses an initial parameter, a list of further run parameters and a trailing length. Each run has three turns plus its parameter. A cyclic shift needs its own proof.

The checker replays the declarations of all 75 local modules against their imported environments. It trusts the installed Lean and pinned Mathlib dependencies. Reproduce from the complete pinned commit because the study also copies shared walker and return modules. It verifies digests for the two files it transforms and the six unmodified upstream files, including the licence and notice. The [window argument](../delayed/window/) adapts Josh Miller’s [MIT-licensed material](../delayed/upstream/LICENSE).

## Logarithmic growth and first returns

The [revision table](studies.csv) pins the [complete proof](https://github.com/lcww1/turmite-lean/tree/a2ec3f22dec2ddf660233f50b3d5594142f13136/studies/logarithmic) and its upstream source. The proof is self-contained within the pinned TurmiteLean checkout. From its root with elan, Lean 4.37.0 and Python 3.10+ run

```sh
python3 -B studies/logarithmic/check.py
```

The 28 December replay checked 67 modules, both theorem types for each exact spelling and 338 axiom reports. The accepted dependencies were propext, Classical.choice and Quot.sound. The [growth reports](../logarithmic/axioms.txt) and [bridge and return reports](../logarithmic/return-axioms.txt) record them by declaration. The optional [source comparison](../logarithmic/make_ledger.py) in this index revision also reconstructs both ledgers byte for byte with `python3 -B studies/logarithmic/make_ledger.py`.

| Field | Reading the [theorem index](../logarithmic/theorems.csv) |
|---|---|
| Identity and phase | Use the exact `word` as written, index zero first. Each fully qualified theorem name is a stable claim identifier. |
| Initial state | All cells zero, head at (0,0) facing north. East and north positive. |
| `growth` | [Ledger](../logarithmic/Ledger.lean) proves [Growth](../logarithmic/Atlas.lean), including logarithmic maximum coordinate distance, a home-face time bound and no nonzero translating tail. |
| `first_returns` | [ReturnLedger](../logarithmic/ReturnLedger.lean) proves no highway and arbitrarily late, long and wide first returns on the shared walker. Their bases can avoid any specified finite set. |
| Premises | Each listed theorem is closed. The proof requires no external entrance replay. The [general theorem](../delayed/) uses a separate mixed-word lower bound. |
| Atlas records | Join the literal to [claims](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/claims.csv) and then by claim ID to [evidence](https://github.com/lcww1/turmite-highway-atlas/blob/main/data/evidence.csv). A previous exclusion can have a different primary proof. |

For LLLRR the [finite-seed theorem](../lllrr/) is stronger. Run `python3 -B studies/lllrr/check.py` independently. The Atlas retains that evidence and distinguishes the extra blank growth claim. A phase shift such as LLRRL changes the all-zero start.

## Layer visits and home excursions

From the [layer visit study](../layer-visits/#checks-and-reproduction), use `python3 -B src/rebuild.py` with Lean 4.37.0 and `python3 -B src/verify.py .` for the archived numerical evidence. The proof driver checks pinned dependencies and the kernel replay separately from the root Lake build. The 30 new axiom reports cover the layer characterisation, first-record tests, energy bounds and the relaxed LLRRL allocation. The finite measurements do not prove that any shifted start satisfies the condition indefinitely.

## Five uniform phases and the radius-34 patch

From [the layer study](../llrrl-layers/#reproduction), run `python3 -B src/rebuild.py` for the Lean 4.37.0 proofs and `python3 -B src/verify.py .` for the finite evidence. The driver fetches the two pinned TurmiteLean revisions and Josh Miller’s pinned dependency.

## LLRRL with Lean 4.37.0

From [the phase-one study](../llrrl/#reproducing-the-study), run `python3 -B study/verify_lean.py` for the five proof modules and `python3 -B study/verify.py` for the saved boards and numerical tables. The proof driver builds both pinned dependencies separately from the root library. The logarithmic upper bound is conditional.

## Check the period-18 highway

With Git and elan installed, run the following from the root of a full clone. It extracts tracked files into a temporary directory, keeping the current branch and any local edits intact.

```sh
python3 studies/verification/check_prefix.py
```

The command checks the [period-18 proof](https://github.com/lcww1/turmite-lean/blob/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/TurmiteLean/Highways/LLRLLR.lean) and prints the axioms for its main declarations. The `--all` option builds [all 86 entries](https://github.com/lcww1/turmite-lean/blob/2dc0a68f4153b6b07f2fc59315c0f20cdb7b6393/TurmiteLean/Highways/Atlas.lean) and compares [the full audit](PrefixAudit.lean) against [recorded output](prefix-axioms.txt).

Positions translate by (−1, −1) every 18 moves from step 38 for every finite suffix of `LLRLLR`. Position, heading and colour read repeat together from step 55. The [independent replay](https://github.com/lcww1/turmite-highway-atlas/blob/main/tools/verify_two.py) also checks the intermediate pose onset of 39.

## Follow the dependencies

[The revision table](studies.csv) identifies the starting checkout, any second source and the check for each example. For a row with two repositories use separate checkouts of both revisions. Read the linked study's instructions before running expensive builds.

- [Clockwise squares, east squares and strips](../coverage/) have an isolated Lake project with selected proof sources.
- [LRRLRLLR](https://github.com/lcww1/turmite-lean/tree/311e11f12348f532ba13474dce2472d72ba96df5/studies/short-sweep/exit) requires the measured entrance conditions for its application to the blank orbit. The area theorem needs additional history.
- [Period 812](https://github.com/lcww1/turmite-highway-atlas/blob/v1.48.0/PERIOD812.md#reproduction) uses the Atlas sources on top of a specific Lean checkout. The recorded earliest onsets come from computations. A formal entrance may be later.

## Single-right classification review

The [OP-02 benchmark and campaign instructions](../op02-campaign/) use the verified length-39 case as a reference. Length 54 remains open. The proposed inputs and runner do not change the classified sets.

In the [length-39 checkout](https://github.com/lcww1/turmite-lean/tree/c5168c6bf22141493dc2348265ffd9e221f6725f/studies/single-right-39), run `python3 -B studies/single-right-39/verify.py` with Python 3.10 or later to compare all 186 regenerated sources. The [instructions](../single-right-39/) separate the literal and compressed replays, standalone case build, archived objects and the [new joint theorem](https://github.com/lcww1/turmite-lean/blob/c5168c6bf22141493dc2348265ffd9e221f6725f/studies/single-right-39/After39.lean). Use C++17 and Lean 4.34.1. The earlier proof libraries are needed for the joint theorem only.

From the [registered checkout](https://github.com/lcww1/turmite-lean/tree/df242e39acfbe490ee79e30c073f7218f9e60a95/studies/single-right-seven) run `python3 -B studies/single-right-seven/check.py` with Python 3.10 or newer to compare the generated proof sources. The [replay guide](../single-right-seven/) separates physical checks, one sample, whole cases and the combined theorem with the earlier parent. Use C++17 and Lean 4.34.1. The [reduction](https://github.com/lcww1/turmite-lean/blob/df242e39acfbe490ee79e30c073f7218f9e60a95/studies/single-right-seven/AfterSeven.lean) distinguishes translation at a given lag from the least period.

[Pull request 1](https://github.com/lcww1/turmite-lean/pull/1) supplies the base checkout for the period-812 work. Its [584 outstanding lengths](https://github.com/lcww1/turmite-lean/blob/56b2de7639d43bfc49d7fc929bc225a9afd0a76f/docs/single_right_reuse_data/outstanding.csv) include 44 below 65. The [later reduction](https://github.com/lcww1/turmite-lean/tree/b540e60e23b4f4d7cb036508c5cb5b643829d8e8/studies/short-sweep/decisions/single) leaves 566 overall and 26 below 65. The [seven-case extension](https://github.com/lcww1/turmite-lean/tree/df242e39acfbe490ee79e30c073f7218f9e60a95/studies/single-right-seven) left 559 overall and 19 below 65. [Length 39](https://github.com/lcww1/turmite-lean/tree/c5168c6bf22141493dc2348265ffd9e221f6725f/studies/single-right-39) leaves **558 overall and 18 below 65**. These are successive proof snapshots. The three proved exceptional lengths do not settle exhaustiveness. Keep the base revision for reproducing older studies.
