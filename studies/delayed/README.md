# Logarithmic growth for an infinite family of turn words

[Main theorem](Family.lean) · [Word construction](Syntax.lean) · [Blank estimates and powers](Corollaries.lean) · [Replay](check.py) · [Axioms](axioms.txt)

For any nonempty list of integers at least three, write that many Ls for each entry and put RR after each run. Append any number of Ls. The result, or its letterwise reflection, has **logarithmic maximum displacement from every valid finite seed and every starting pose**. There is no length bound.

For example, runs of five and three followed by two extra Ls give `LLLLLRRLLLRRLL`. A long trailing run wraps straight into the first run. The exact languages are full matches of `(?:L{3,}RR)+L*` and `(?:R{3,}LL)+R*`. Index zero is the background. A rotation changes the rule on that background. The shifted word `LLRRL` belongs to neither language, as proved in `shifted_excluded`. Its [upper bound](../llrrl-layers/) remains conditional.

## Reading the statements

`TurmiteLean.Highways.Delayed.finite_start` in [Family.lean](Family.lean) quantifies over the orientation, an initial run parameter, a list of further parameters, the final padding, the word and the starting state. In Lean the run parameters count the extra letters beyond the first three. The argument `true` selects the L-first family. Every run and the padding are arbitrary natural numbers in this representation.

[Reflection.lean](Reflection.lean) also proves a direct symmetry for any valid word and state, including infinite paint. Interchange L and R, negate east, swap east and west headings, and reflect the board while keeping each index. The full states agree under this transformation at every time. `Code.opposite` identifies these two words with the two orientations above.

The walker is the existing [literal WordWalker](../coverage/TurmiteLean/Highways/WordWalker.lean). A cell holds an index into the full word. Read before turning, increment that index modulo the length and step in the new direction. East and north are positive. [Valid and Painted](../short-powers/Memory/Common.lean) require every index to be in range and every cell outside some finite set to be zero. The ant can start anywhere facing any cardinal direction.

Let M(T) be the maximum, over times 0 through T inclusive, of the larger absolute coordinate difference from the initial site. Let B(a,T) count times 0 through T−1 when that distance is at least a. The fields of `Growth` give the following results.

- **M(T) = Θ(log T)** as T tends to infinity. For every integer T ≥ 1, M(T) ≤ log(T)/log(50/49) + C for a start-dependent constant C.
- Some natural c and K give B(c+r,T) ≤ (49/50)ʳ T + K for every r and T. Some fixed site is visited arbitrarily late. The proof does not identify that site.
- No positive period and nonzero displacement can translate the sufficiently late head path. This uses positions alone.
- First returns can be arbitrarily late, long and wide together, based outside any prescribed finite set and ending on a nonzero read. Memory ages are unbounded. [DeepRead](../return-excursions/Wide.lean) and [Branches](../return-excursions/Results.lean) use the existing definitions. The base of the first return may vary.

[Corollaries.lean](Corollaries.lean) gives three further checks. `five_left` is the finite-paint pilot for `LLLLLRR`. `Code.power_start` allows every positive literal power, with arbitrary valid paint in the larger alphabet. For a blank north-facing ant at the origin, `Code.blank_upper` gives M(T) ≤ 35 floor(log₂ T) + 36 for T ≥ 1, and `Code.blank_home` gives T ≤ 50(H(T) + 3). H counts pre-turn ticks on the initial face, including consecutive ticks. The face is on the left for the L-first word and the right for its reflection. H need not count returns to the origin. These last two bounds are specific to the blank pose.

## How the length limit is removed

1. [Syntax.lean](Syntax.lean) assigns the labels 0, 1, 2, 3, 4 to a minimal block. Extra turns and final padding receive label zero. A proof by induction checks the successor at every index, including the wrap. The only extra transition is 0 → 0. `literal` proves that the turn list equals the specified runs.
2. [TransferAll.lean](TransferAll.lean) projects the full unbounded counts to literal phases. The auxiliary frame has south positive. In the L-first case the east axis also reverses and the turns swap. A translation by zero or one unit aligns arrival parity. Neither operation rephases the board. `Code.one_step` and `Code.trajectory` identify the full state at every time.
3. [WindowLocal.lean](window/WindowLocal.lean) permits an initial partial stay and a pending second crossing. A delayed right still consumes a physical move. It contributes two units of slack to the [site potential inequality](window/Window.lean). A site with label zero contributes zero initial weight, even when its stored phase is nonzero. Only finitely many initial marks can spoil face parity. Outside a sufficiently large ball the 49/50 contraction applies. [Estimate.lean](Estimate.lean) converts the time bound to a radius estimate and recurrence.
4. For the lower bound [OrderAll.lean](OrderAll.lean) projects the same walk to Miller’s mixed-word model. For letter frequencies p and q let λ = √(1 + 2/(pq)). For every a < 1/(2 log λ), eventually M(T) ≥ a log T. This lower estimate allows arbitrary valid paint, even infinite support. The coefficient depends on the word. No fixed run counter is needed.
5. [Recurrence](../coverage/TurmiteLean/Highways/Recurrence.lean) rules out translation. The general excursion theorems then apply. [PowersAll.lean](PowersAll.lean) checks the clock through every concatenation boundary.

The earlier [167 blank proofs](../logarithmic/) remain independently replayable with their original integer bounds. The new result does not give a sharp growth constant, growth of visited area or a classification of other phases.

## Reproduction

From the TurmiteLean root, with Python 3.10+, Git and elan, run

```sh
python3 -B studies/delayed/check.py
```

This builds a fresh temporary project using Lean 4.37.0 and the [pinned Mathlib dependency](build/lakefile.toml). A first run needs network access and several gigabytes for the dependency checkout and binary cache. Use `--keep /path/to/new-directory` to retain the staged files. The optional `--packages /path/to/.lake/packages` reuses a trusted matching dependency tree. The script verifies package revisions and tracked changes before reuse. The default core toolchain is unchanged.

[The checker](check.py) takes the physical upper-bound modules from the earlier logarithmic study, removes only the old clock’s two lower-bound counters and their obligations, and ends the main file before the old lower estimate. It checks both input hashes. The shared physical walker and return definitions are copied unchanged. [Regression generation](regression.py) verifies the original list against the full language through length 16. It applies the arbitrary-seed theorem to those 167 literals and their reflections and to three longer cases in both orientations, including a 37-letter run, unequal blocks and 41 trailing letters. The 340 applications are regression tests. The general proof uses induction on arbitrary lists.

The checker compares 33 axiom reports to [axioms.txt](axioms.txt), permits only propext, Classical.choice and Quot.sound, and calls leanchecker on all local modules. Lean and imported Mathlib modules are dependencies of that replay.

## Origin and credit

Liam Welsh, working with OpenAI Codex, extended the delayed clock, window argument and state transfers, and is responsible for this adaptation. Josh Miller (Wander) directed the [blank RRRLL proof](https://github.com/josh150/rrrll-logarithmic-growth/tree/a113641a1e73fc54e25b547cce4722e2f3e37c6a) and the [finite-start and mixed-word proofs](https://github.com/josh150/rrrll-finite-starts/tree/281f753996d91165139c4d9750fe4defdf0fe660). The window files, distance and recurrence estimates and order argument adapt the latter work. See the [upstream file list](upstream/README.md), [MIT licence](upstream/LICENSE), [notice](upstream/NOTICE), [earlier study credits](../logarithmic/#credit) and [repository terms](../../REUSE.md).
