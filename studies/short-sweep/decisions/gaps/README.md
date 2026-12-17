# LLRR and the cost of a gap

[TerminalLoad](lean/TerminalLoad.lean) bounds the time spent in a region from its width and directional counts. [GapClock](lean/GapClock.lean) charges only long gaps and turns a quadratic cumulative charge budget into a quadratic discovery clock. [BandClock](lean/BandClock.lean) reduces this premise to a bound on each successive doubling of the area. No proof of that infinite sequence of inequalities is claimed.

The [early witnesses](lean/Witness.lean) and [axiom checks](lean/Audit.lean) concern the formal statements. [Count obligations](lean/CheckCounts.lean) and [charge obligations](lean/CheckCharge.lean) are separate checks of arithmetic on measured rows. The scripts in [source](source/) expect the full study layout.

Use the [reproduction guide](https://github.com/lcww1/turmite-field-atlas/tree/aba673f8d781bb1646cca7c53b756be6e2bac657/data/short-sweep/decisions/gaps/REPLAY.md) with [the pinned OverflowGrowth development](https://github.com/lcww1/turmite-lean/tree/23949e62679c38ddfd8125df6734f2d72def29d6). [Definitions, costs and open conditions](https://github.com/lcww1/turmite-field-atlas/tree/aba673f8d781bb1646cca7c53b756be6e2bac657/data/short-sweep/decisions/gaps/Terminal.md) · [Independent dynamics](https://github.com/lcww1/turmite-field-atlas/tree/aba673f8d781bb1646cca7c53b756be6e2bac657/data/short-sweep/decisions/gaps)
