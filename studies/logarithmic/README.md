# Logarithmic growth and wide first returns for 167 blank walks

[All 167 statements](theorems.csv) · [Growth proofs](Ledger.lean) · [Walker equivalence](Bridge.lean) · [First returns](ReturnLedger.lean)

The maximum distance grows as Θ(log T) for each listed spelling, including `LLLLLRR`, `LLLLRRL` and `LLLRRLL`. None can enter a translating highway. For any time cutoff, duration and radius, there is a later first return lasting longer and travelling farther, ending on a nonzero read. Its base can avoid any prescribed finite set. Different trips may have different bases.

The [arbitrary-length theorem](../delayed/) now covers the whole language and its reflection from any valid finite seed. This earlier study retains 167 individual blank-start theorems and their explicit constants. Through length 16 the L-first words in the list are exactly the full matches of `(?:L{3,}RR)+L*`. The proof checker independently enumerates all 65,535 L-first spellings. The phase at the beginning matters. For example, LLLRR is included and LLRRL is outside the list. See the separate [finite-seed result for LLLRR](../lllrr/) and [conditional reduction for LLRRL](../llrrl/).

## Origin and scope

This Lean 4.37.0 project extends [Josh Miller's proof for RRRLL](https://github.com/josh150/rrrll-logarithmic-growth/tree/a113641a1e73fc54e25b547cce4722e2f3e37c6a). The proof uses the finite search, reduction of excursions and local charging argument from that project. See [LICENSE](LICENSE), [NOTICE](NOTICE) and the [upstream attribution](https://github.com/josh150/rrrll-logarithmic-growth/blob/a113641a1e73fc54e25b547cce4722e2f3e37c6a/README.md#origins-and-credit). The extension, Atlas transfer and per-word proofs were prepared with Codex. This derivative is separate from Miller's release.

## What the theorem says

For each literal in [Ledger.lean](Ledger.lean), theorem `Audit.word_WORD` proves [Atlas.Growth](Atlas.lean). Begin at (0,0) facing north, with positive axes east and north. Read the old symbol, turn, increment modulo the literal length and advance. For every positive integer T, let b be floor(log₂ T), M the largest infinity norm over positions 0 through T, and H the number of ticks 0 through T−1 at which the face on the left of the incoming heading has north-east corner (0,0). The proof gives

    b ≤ 30 M + 6
    M ≤ 35 b + 36
    T ≤ 50 (H + 3).

No positive period translates all sufficiently late head positions by a fixed nonzero vector. H counts face occupancy, including consecutive ticks. The estimate gives no origin return frequency or sharp logarithmic coefficient. It does not identify a visited-area asymptotic.

## Why extra turns work

[Plane.lean](Plane.lean) uses a clock with labels 0,1,2,3,4. In Miller's frame the labels mean right, right, right, add a mark, erase a mark. Only label 0 can repeat. A self-loop there consumes one physical right turn. In [Raw.lean](Raw.lean) the single-site inequality is now one-sided. A delay increases the right-hand side by two, and leaves both the potential and crossing count unchanged. The bound on the fraction of crossings is still 2/5. [Debit.lean](Debit.lean) only requires an upper bound on the next label. After an erasure at least three original rights still precede an addition at that site. [Upper.lean](Upper.lean) bounds the label before a first face record. [Visible.lean](Visible.lean) uses a mark precisely at label 4. These facts preserve the original finite search and its 49/50 contraction at a first record.

The lower estimate uses two counters below 16, increasing respectively on each right and each left. [Traffic.lean](Traffic.lean) charges visits against the two neighbours on the higher diagonal. At even parity a left requires arrival from the south or departure east. At odd parity a right requires arrival from the east or departure south. The counters bound intervening visits. The resulting bound is T ≤ 64^(5M+1).

[Transfer.lean](Transfer.lean) proves conjugacy of complete states. Complement the letters, swap east and west, and convert south-positive coordinates to north-positive. At each site reduce the unbounded visit count modulo the actual literal length. No phase shift is allowed. [Certificate.lean](Certificate.lean) checks the clock table at every index including wraparound and lifts it to all visit numbers. Each declaration in Ledger explicitly names a string. Neither a simulation nor trust in a word generator is required for a listed theorem.

## First returns in the shared model

[Bridge.lean](Bridge.lean) maps the literal string to the existing [WordWalker](../coverage/TurmiteLean/Highways/WordWalker.lean). Both use east and north as positive directions. The proof checks the read before the turn, the tape update, movement and full state at every time. It proves equivalence of the positional highway predicates for every nonempty string on the blank walk. All certified words use only L and R. The bridge makes no further reflection or phase adjustment.

For each word, [ReturnLedger.lean](ReturnLedger.lean) checks both letters occur, transfers the exclusion and applies [deep_read](../return-excursions/Wide.lean). Its conclusions use the existing walker. The forbidden finite set applies to the base. A second finite list restricts the offsets that the excursion must leave. The proof does not single out the origin.

## Reproduction

From the repository root with Python 3.10+ and Lean 4.37.0 available through elan, run

```sh
python3 -B studies/logarithmic/check.py
```

The script checks the SHA-256 digests of the four unchanged upstream Lean files and verifies the compiler version. It stages the study and the existing walker, memory and excursion sources in a fresh temporary Lake project. It builds both ledgers, replays the resulting modules with leanchecker, and type-checks two statements for each exact string. It compares 167 growth reports, four bridge reports and 167 return reports with [axioms.txt](axioms.txt) and [return-axioms.txt](return-axioms.txt). The only permitted dependencies are propext, Classical.choice and Quot.sound. The script does not use an external search result or Mathlib.

For the standalone 24-module growth proof only, run `sh studies/logarithmic/check.sh`. The two files importing the existing walker are staged by the full checker. The legacy core toolchain is unchanged.

## Credit

Liam Welsh, with OpenAI Codex, adapted the delayed clock, enumeration and literal transfer, and connected these results to the return-excursion library. Josh Miller (Wander) directed the original blank RRRLL proof. Search, Check, Root0 and Root1 are unchanged from the pinned source above. The derived files retain the upstream [MIT licence](LICENSE) and [provenance notice](NOTICE). See also [the repository terms](../../REUSE.md).
