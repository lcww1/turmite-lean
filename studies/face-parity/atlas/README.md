# From homing ants to 360 highway exclusions

Liam Welsh · 1 January 2027 · [Exact words and theorems](theorems.csv) · [Axiom reports](axioms.txt)

[Josh Miller’s Homing Ants](https://github.com/josh150/homing-ants/tree/676973e9749ace20fe60731800acd8915ff425cd) bounds how far a large class of ants can travel. Here the conclusion is about **head positions alone**. For every listed L-first spelling on a blank grid, the head never settles into a path that repeats with a fixed nonzero displacement. Each [literal theorem](AtlasLiteral.lean) states this directly for the [TurmiteLean walker](../../../TurmiteLean/Highways/WordWalker.lean) and its [TranslatedTail predicate](../../../TurmiteLean/Highways/Recurrence.lean).

The [30 December Atlas ledger](https://github.com/lcww1/turmite-highway-atlas/blob/a4148e8e69f5c770f64ac78e9912f026a1451410/data/coverage/rules.csv) had already excluded 226 of the 360 representatives. The remaining **134** had finite evidence only. The classification comes from comparing the CSV files. The 360 exclusions themselves are Lean theorems.

## Which rules qualify?

Exchange L and R in the Atlas word to get Miller’s word W. Keep the first letter fixed in place. W must have both letters, an even count of L and θ below one. Pair the Ls in order. When pair k closes, let O and I count the Rs so far outside and inside pairs. The [exact tests](https://github.com/josh150/homing-ants/blob/676973e9749ace20fe60731800acd8915ff425cd/Solution.lean#L33-L43) apply at every such closing.

* If every pair consists of adjacent Ls followed by R, require 9O > 26k. The following R can be the first letter of the next copy.
* Otherwise require O > 3(I + k).

| Atlas literal | W | Calculation | θ |
|---|---|---|---|
| `LLLLLLLRLR` | `RRRRRRRLRL` | 7 > 3(1 + 1) | 9/10 |
| `LLLLLRRLRR` | `RRRRRLLRLL` | 45 > 26 and 54 > 52 | 44/45 |

The last pair in the second example illustrates why the distinction matters. Its general inequality would read 6 > 6. No cyclic rotation or shortening of a power is used. Failing these sufficient conditions leaves the highway question open to other methods.

## Proof

Miller’s [distance_upper](https://github.com/josh150/homing-ants/blob/676973e9749ace20fe60731800acd8915ff425cd/Solution.lean#L89-L100) supplies the bound on maximum room distance M(T) through the landing at T. His theorem about periodic turns is a different statement. The transfer uses the distance bound directly and needs no hypothesis about turns, headings or symbols repeating.

1. The head is a corner of its room. In either coordinate, the difference between its initial and current corner offsets is at most one. Thus its distance from the start at every time through T is at most M(T) + 1 in the infinity norm.
2. Suppose a period p > 0 and shift D ≠ 0 work from N on. The head positions at N and N + kp differ by kD. Some coordinate changes by at least k. Hence k ≤ 2(M(T) + 1) whenever T ≥ N + kp.
3. Take T = (N + p + 1)(k + 1)². Miller gives M(T) ≤ log(T)/log(1/θ) + C. His lemma `WordAnt.log_lt` gives a k for which twice that upper bound plus two is strictly less than k. This proves the contradiction in [AtlasBridge.lean](AtlasBridge.lean).
4. [AtlasWalker.lean](AtlasWalker.lean) proves that each physical move commutes with changing coordinates from east/south to east/north. Compass headings are preserved. Taking Miller’s left side already exchanges the letters back to the literal Atlas word. Both walkers read the old phase before incrementing modulo the full length. Induction identifies the blank orbits starting north at the origin. Division with remainder converts a translated tail in block form to the fixed-lag equation above.

The distance argument works for Miller’s finite starts. The 360 TurmiteLean conclusions here concern blank starts. They do not require the [sharper first-arrival estimate](../DECAY.md).

## Reproduction

The root build uses Lean 4.34.1. The transfer is a separate check under Miller’s Lean 4.37.0 and pinned Mathlib. It recompiles the TurmiteLean dependencies from their unchanged sources. No compiled objects cross Lean versions.

From the TurmiteLean root, with Git, Python 3, Elan and shasum, use an unused sibling directory.

```sh
lake build
git clone https://github.com/josh150/homing-ants.git ../homing-ants
git -C ../homing-ants checkout --detach 676973e9749ace20fe60731800acd8915ff425cd
(cd ../homing-ants && lake exe cache get && sh replay.sh)
python3 -B studies/face-parity/atlas/check.py ../homing-ants
```

Without the checkout argument the checker verifies the enumeration and generated sources only. With it, the checker also verifies the upstream revision and manifest, builds Solution and Examples, compiles the four local modules and runs leanchecker. It compares all 724 axiom reports to the expected list. Only propext, Classical.choice and Quot.sound occur. [AtlasCases.lean](AtlasCases.lean) checks mixedness, parity, the literal complement and the exact rational θ of every entry using Miller’s proved real-to-rational identity. Python enumerates the list through length 16. No simulation enters the proof.

**Credit.** Josh Miller (Wander) supplied the growth theorem, room model, tables, exact membership tests and their Lean proofs. The transfer was developed under Liam Welsh’s direction with OpenAI Codex. Claude Code and Antigravity reviewed the mathematics. See Miller’s [project credits](https://github.com/josh150/homing-ants/blob/676973e9749ace20fe60731800acd8915ff425cd/README.md#credit), [MIT licence](../homing/LICENSE) and [provenance notice](../homing/NOTICE).
