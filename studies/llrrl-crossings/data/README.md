# Saved records and derived columns

The M2 data come from Liam Welsh’s 28 December 2026 nine-shell calculation, using the site-count packet through the first arrival at radius 34. The M5 [layer and board files](../../layer-visits/llrrl/) are from the [trillion-move study](https://github.com/lcww1/turmite-lean/tree/21eec0759860f9ed683337b86f35f7d0e1e9bf73/studies/layer-visits). This study checks agreement and derives bounds from the saved data. It does not independently establish the trajectory. See [the earlier study](../../layer-visits/) for the simulation instructions.

The three CSVs were copied from the M2 packet with LF endings. The hashes below identify the original bytes before line-ending normalisation.

| Here | Original | SHA-256 |
|---|---|---|
| [reads.csv](reads.csv) | results/times.csv | ddaa22a3e59765600fe234639cc2b98ee92274f428b90b25c1a076f9dff2193e |
| [landings.csv](landings.csv) | records.txt | 373632f5796b7d8e3b810e6f58037964c62fd17752ce93395c1c183683b65883 |
| [shells.csv](shells.csv) | evidence/records.csv | 28c1d95f24ffbf496502e91e0b1bfc6c868d178eca4a456f02d91b0d02738fb6 |

In reads.csv the first column r identifies the first time the running radius reaches r. Each row gives x, y and the number n of reads at that site strictly before the landing. An absent site has zero reads. Each row in landings.csv gives R, T, x, y without a header, with physical x east and y north. In shells.csv the columns A1 through A21 are cumulative counts of crossings that change face ring, present only for widths below R. The last four columns are diagnostics from earlier multiplier searches and are unused here. The proof uses no finite enumeration assumptions from that work.

## Reading [comparison.csv](../comparison.csv)

- R, T, x, y give the first landing. The cut d = ⌊(R−1)/2⌋ and width m = ⌊R/2⌋ are different quantities. B = (2R+1)². F counts sites of colour 4. maxScore is the largest origin score on cuts 0 through d.
- H and Hnext sum M5 pre-turn layer visits from d and d+1 respectively. Cmin and Imin are lower bounds from Hnext, the local inequality and the score at cut d. Specifically C ≥ max(0, ⌈(20 Hnext − 140)/49⌉, ⌈(2 Hnext + S)/5⌉) and I ≥ max(Hnext, ⌈(5 Cmin − S)/2⌉).
- C and I are exact crossing and read counts at the origin cut. A counts the crossings changing face ring in the landing square. The square column counts all crossings in that square. goodInner counts good cuts among 0 through d using exact C. All five columns are blank when the necessary M2 per-site counts are missing.
- priorR gives the latest strictly earlier M2 record available, or 0 for the empty prefix. priorA and priorSquare use its counts with the **current** centre and width. These are lower bounds because counts are cumulative. No step is added twice within any one total. Counts in different rows can overlap.

Run the [evidence checker](../verify.py) with Python 3.10 or later. The optional --write switch regenerates comparison.csv. For ordinary verification the checker reads the inputs and compares the output byte for byte without writing.
