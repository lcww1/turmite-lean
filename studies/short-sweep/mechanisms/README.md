# Read ages, a missed visit and the cost of discovery

18 December 2026 · [Highway Atlas](https://lcww1.github.io/turmite-highway-atlas/sweep-mechanisms.html) · [Field records and calculations](https://github.com/lcww1/turmite-field-atlas/tree/06a4f642a058911fde0a5d2a0a92a03bbcd33b63/data/short-sweep/mechanisms) · [Earlier memory criterion](../decisions/memory/)

Can the same rule require three different amounts of history? For two fixed words, changing the initial paint gives examples with bounded, square-root and linear maximum lookback. This directory isolates the new formal steps. Each link below names the part still supplied by a calculation or an explicit hypothesis.

## Proof guide

| Result | Lean source | Scope |
|---|---|---|
| Square-root bounds for the 16- and 18-letter preparations | [Literal results](memory/Results.lean) · [lookback](memory/Lookback.lean) · [envelopes](memory/Envelopes.lean) | For each word the maximum squared age is bounded above and below by constant multiples of the elapsed time, subject to finite paint, a clear diagonal and coverage of the steps by the specified boxes. The [seed and schedule checks](https://github.com/lcww1/turmite-field-atlas/tree/06a4f642a058911fde0a5d2a0a92a03bbcd33b63/data/short-sweep/mechanisms/memory/proof) are external. The sharp constants use a separate [corner calculation](https://github.com/lcww1/turmite-field-atlas/tree/06a4f642a058911fde0a5d2a0a92a03bbcd33b63/data/short-sweep/mechanisms/memory). |
| Live paint across a cut | [Finite identity](memory/Cuts.lean) · [one-step changes](memory/Pulse.lean) · [boundary term](memory/Boundary.lean) | The identity accounts for the initial paint and the intervals still open at the end. The stronger boundary bound assumes the fitted geometry. See the [pointwise comparison](https://github.com/lcww1/turmite-field-atlas/blob/06a4f642a058911fde0a5d2a0a92a03bbcd33b63/data/short-sweep/mechanisms/memory/rectangle/PHASE.md). |
| The first turn that breaks the forecast | [Conflict](columns/Conflict.lean) | The [events](https://github.com/lcww1/turmite-field-atlas/blob/06a4f642a058911fde0a5d2a0a92a03bbcd33b63/data/short-sweep/mechanisms/columns/replay/events.csv) and absence of intervening departures force old colours 6 and 5 and opposite turns. The [complete replacement](https://github.com/lcww1/turmite-field-atlas/tree/06a4f642a058911fde0a5d2a0a92a03bbcd33b63/data/short-sweep/mechanisms/columns) was reconstructed by direct replay. |
| The eight-cell exit | [Contacts](columns/Ports.lean) · [transfer](columns/Validity.lean) · [repairs](columns/Repair.lean) · [conditional theorem](columns/Consequence.lean) | The exit follows for the admitted scripts. Indefinite supply of contacts by the exterior is open. [Exact hypotheses](https://github.com/lcww1/turmite-field-atlas/blob/06a4f642a058911fde0a5d2a0a92a03bbcd33b63/data/short-sweep/mechanisms/columns/replay/PORTS.md) |
| From directional traffic to a quadratic discovery clock | [Traffic](gaps/Traffic.lean) · [returns](gaps/Returns.lean) · [finite census](gaps/Census.lean) | For a valid gap decomposition with the initial allowance, sufficient width and traffic bounds on every doubling interval imply the quadratic estimate. The finite census verifies the supplied totals. The [measurements through 16,777,215 gaps](https://github.com/lcww1/turmite-field-atlas/tree/06a4f642a058911fde0a5d2a0a92a03bbcd33b63/data/short-sweep/mechanisms/gaps) cannot discharge the universal hypotheses. |
| A forced return to F | [Volley](entrance/Volley.lean) | The proof uses a three-cell local transition system. The [repaired high-G entrances](https://github.com/lcww1/turmite-field-atlas/tree/06a4f642a058911fde0a5d2a0a92a03bbcd33b63/data/short-sweep/mechanisms/entrance) still have paint farther away. Blank reachability at G remains open. |

## Replay the formal work

Use Lean 4.34.1, Lake and leanchecker from the same toolchain, Python 3.11 or later and a fresh directory. Set `FIELD` to the [Field Atlas at the evidence commit](https://github.com/lcww1/turmite-field-atlas/tree/06a4f642a058911fde0a5d2a0a92a03bbcd33b63), `BASE` to a separate [LLRR checkout at 586cc16](https://github.com/lcww1/turmite-lean/tree/586cc168eaf5ebb3cb043267c010e3a5082232a6) and `SCRATCH` to a new path. Use absolute paths. Run these commands from this directory.

~~~sh
(cd "$BASE" && lake build TurmiteLean.Parity.OverflowGrowth)
bash check.sh "$FIELD" "$BASE" "$SCRATCH"
~~~

[check.sh](check.sh) checks the [19 source files](sources.sha256) against the evidence commit, regenerates the envelopes and finite census, and runs separate builds to keep local module names isolated. Kernel replay checks each imported formal component in its own context. The default Lake build of this branch covers the parent library. The study requires the additional command above. [Replay receipt](replay.log)
