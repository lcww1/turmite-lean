import TurmiteLean.Highways.SingleRight.QuickChunks

/-! Two literal blank runs up to the step before a disagreement.
The subsequent shared window is checked in Rejoin. -/

set_option maxHeartbeats 0
set_option maxRecDepth 200000

#quick_part srAt63p0 61 256 "" 8192 68740
#quick_part srAt64p0 62 256 "" 8192 68740
#join_quick srAt63 srAt63p 1 256
#join_quick srAt64 srAt64p 1 256
