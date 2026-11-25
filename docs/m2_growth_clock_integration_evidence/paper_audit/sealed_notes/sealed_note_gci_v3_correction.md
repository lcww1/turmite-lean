# Sealed note, correction 3 (orchestrating session) — still before any audit draft by the subagent

A7 of addendum 2 contains an error of mine, found on re-reading it: for LLRR the turn word is L, L, R, R on the
symbols 0, 1, 2, 3, so `rotorOf` is the HIGH bit of the symbol and `parity` the low bit. A 0 ↔ 2 exchange
therefore FLIPS the rotor at the cell; it does not keep it. Consequently, in the growth-strategies witness
(steps 26,464 and 26,480; four cells changed by 0 ↔ 2) the two returns have DIFFERENT rotor fields at those four
cells. The hypothesis of `returns_even_cell_raised` (equal rotor fields) is not met, the theorem says nothing
about that pair, and there is no tension. What the pair does show for §5: it agrees in footprint, outer symbols,
pose and edge-crossing parity yet differs in rotor field — the very datum that the M6 return data carry — so it is
not a candidate for `BlankReturnDataEq`. (To verify from the M2 definitions before any of this is written into
the report: `rotorOf` on Symbol; that `BlankReturnDataEq` includes rotor-field equality — `collision_change_data`
derives it.)
