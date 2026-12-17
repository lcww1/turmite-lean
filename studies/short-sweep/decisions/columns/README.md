# From local passages to the 19-letter walk

The first arrival in a new column splits the walk into a fixed climb, a journey over old sites and a fixed ending. [GateBridge](proof/GateBridge.lean) and [FiniteExit](proof/FiniteExit.lean) give the local exit reduction. [Stack](proof/Stack.lean) checks the two passages through a marked stack, including the extra 16 moves per marker. [North](proof/North.lean) changes coordinates back to the original orientation and links the exit condition to the memory criterion. [Control](proof/Control.lean) treats the 78-column comparison.

The stack input and the required exit pose at all sufficiently late columns have not been proved for the blank trajectory. The finite tests measure them. See the [proof boundaries](https://github.com/lcww1/turmite-field-atlas/tree/aba673f8d781bb1646cca7c53b756be6e2bac657/data/short-sweep/decisions/columns/METHOD.md), [physical checks](https://github.com/lcww1/turmite-field-atlas/tree/aba673f8d781bb1646cca7c53b756be6e2bac657/data/short-sweep/decisions/columns) and [failure of the forecasts](../breaktest/).

To replay, run [check.sh](proof/check.sh) in a fresh directory with the absolute path to this proof folder as its argument. The script includes the transitive sources used in the bridge.
