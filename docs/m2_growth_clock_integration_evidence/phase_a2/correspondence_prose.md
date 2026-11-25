## Conventions preserved (commission §3 A)

- **Turn–increment–move** (`step`): `step w s` reads `old := s.read`, the symbol of the current cell; turns the
  heading by the rotor `w.turns[old]?.getD Rotor.left` with the library's `Parity.turn`; moves to
  `neighbour s.cell h`; and writes `(old + 1) % w.turns.length` into the cell it left.
- **Blank start, origin and north heading** (`blank`): `{ cell := (0, 0), heading := Side.north, symbols := fun _ => 0 }`.
- **Physical step time** (`orbit`): in the source, `orbit w 0 = blank` and `orbit w (t+1) = step w (orbit w t)`:
  one step per unit of time. `#print` shows the compiled `Nat.brecOn` form of the same definition.
- **Return and lap indexing** (`T`, `field`, `L`):
  - `T i = Parity.returnTime Parity.blank … i` is the library's `i`-th return time of the blank parity walker,
    with `T 0 = 0`.
  - `field i = Parity.lapIter i Parity.blank` is the library's stage field at that return.
  - `L i = (circuit i).length` is the length of the lap that starts at `T i`, so `T (i+1) = T i + L i`, as the
    proof of `aligned` uses.
- **Symbol and heading conventions** (`ofParity`, `ofParity_step`, `llrr`):
  - `ofParity` keeps cell and heading, and reads the parity walker's `Fin 4` symbol as a natural number.
  - `llrr` is the word `[left, left, right, right]`.
  - `ofParity_step` proves that one library step followed by `ofParity` equals `ofParity` followed by one
    `step llrr`. `fast_parity` proves `orbit llrr t = ofParity (W Parity.blank t)` for every `t`.
- **No second LLRR semantics was created.** The word walker is the M5's (`WordWalker.lean`, byte-identical), and
  `ofParity_step` and `fast_parity` are the proved correspondence to the library's parity walker.

## The inclusive visited-set convention (commission §3 B)

- `GrowthClock.Seen w t x` is **inclusive**: `∃ u, u ≤ t ∧ (orbit w u).cell = x`, the cells occupied at the times
  `0, …, t`, the present cell included. `AreaClock.sites w t` lists exactly these cells (`mem_sites`), and
  `AreaClock.area w t` counts them.
- The library walker's flag `(W Parity.blank t).visited` is **strict**. [V2] `visited_iff_before` proves
  `(W Parity.blank t).visited x = true ↔ ∃ u, u < t ∧ (fast u).cell = x`: a cell is marked during the step that
  leaves it.
- [V1] `seen_iff_visited_succ` proves `Seen llrr t x ↔ (W Parity.blank (t+1)).visited x = true`: the inclusive
  footprint at time `t` is the walker's visited set at time `t+1`.
- **Endpoint case**, a return `T i` with `0 < i`. [V3] `seen_at_return` proves
  `Seen llrr (T i) x ↔ visitedIter i Parity.blank emptyVisited x = true`: there the inclusive footprint equals the
  stored visited set of the `i`-th return.
- **Initial case**, `i = 0`. [V4] `seen_at_start` proves
  `Seen llrr (T 0) (0,0) ∧ visitedIter 0 Parity.blank emptyVisited (0,0) = false`: the origin is seen at `T 0`, and
  the stored visited set of return `0` does not contain it. [V4] proves this difference at the origin and nothing
  more.
- Each of `Seen`, `sites` and `area` is the inclusive notion at the time written. The walker's `visited` set and
  the stored `visitedIter` are related to it only through [V1]–[V4], each at the time that it states.

## Differences from the M5 sources

1. **Import lines.**
   - `FourLeftFourRight`: `import TurmiteLean.Highways.PairedReturns` became `import TurmiteLean.Highways.WordWalker`.
   - `TourStarts`: `import Footprint` became `import TurmiteLean.Highways.ZeroTours`.
   - `Clock`: `import DebtGrowth` became `import TurmiteLean.Highways.TourStarts`.
   - `EdgeClock`, line 1: `import Clock` became `import TurmiteLean.Highways.Clock`.
2. **The three reduced modules.** Each begins with a new header doc comment, and every declaration it keeps is
   source text, byte for byte (`phase_a/verbatim_check.txt`).
   - `FourLeftFourRight` keeps `word`. Its 6 theorems and 5 `#print axioms` lines are omitted.
   - `TourStarts` keeps `R`, `clock_mono`, `index_unique`, `discovery_tour_even`, `physical_offset` and one
     `#print axioms` line. Omitted: 10 declarations, 7 `#print axioms` lines and the module docstring.
   - `Clock` keeps `Z` and `discoveries_plus_zero`. Omitted: 23 declarations, 7 `#print axioms` lines, the module
     docstring, and the mid-file `open DebtGrowth (partitionDebt cost excess)` command, whose aliases no kept text
     uses (`phase_a/collision_check.txt`).
   - There is no `Footprint` module: no integrated result needs any declaration of `Footprint.lean`.
   - The full list is in `declaration_map.tsv`.
3. **Module names and private-name prefixes.** The M5 compiled `TourStarts`, `Clock` and `EdgeClock` as root
   modules; here they are `TurmiteLean.Highways.TourStarts`, `…Clock` and `…EdgeClock`, with the namespaces of the
   source.
   - Private constants are therefore named `_private.TurmiteLean.Highways.<Module>.0.…` here.
   - On the M5, the three root-compiled modules have `_private.<RootModule>.0.…` instead.
4. **Hygienic binder names.** In those three modules some kernel terms differ from the M5's only in hygienic binder
   names, whose text contains the module name (`term_correspondence/README.md`, `term_correspondence/term_status.tsv`):
   - the values of several declarations;
   - the types of auxiliary `_proof_` constants and of three EdgeClock helpers.
5. **Library imports.** The reduced chain no longer reaches `TurmiteLean.Parity.Reflection` and
   `TurmiteLean.Parity.ReflectionLap`. Neither has an attribute, instance, notation, macro, syntax, export or option
   command (`phase_a/analysis.txt`, §6).
6. **No statement differs.**
   - Every statement of a kept declaration is byte-identical source text.
   - In `term_status.tsv` the type of every public declaration of the eight M5 modules is `identical` (checked by
     `make_tables.py`).
   - The four library-named auxiliary lemmas in the kernel audit are described in `INTEGRATION_MANIFEST.md`, §6.
