import Sites
namespace Sweeper.Memory.Back
open Shape Band
set_option maxRecDepth 300000
set_option maxHeartbeats 500000000
def positionsD1 : List Slot := [⟨mid,228,46,19⟩,
⟨mid,229,47,20⟩,
⟨mid,230,46,21⟩,
⟨mid,231,45,20⟩,
⟨mid,231,46,19⟩,
⟨mid,231,45,18⟩,
⟨mid,232,46,17⟩,
⟨mid,233,47,18⟩,
⟨mid,234,46,19⟩,
⟨mid,234,45,18⟩,
⟨mid,234,44,19⟩,
⟨mid,233,45,20⟩,
⟨mid,233,46,19⟩,
⟨mid,233,45,18⟩,
⟨mid,233,46,17⟩,
⟨mid,233,45,16⟩,
⟨mid,233,44,17⟩,
⟨mid,233,45,18⟩,
⟨mid,232,46,17⟩,
⟨mid,232,47,18⟩]
theorem okD1 : verify (dSpec (northB 1).length (northP 1)) (dropTile) (downPre) (downPost) positionsD1 := by decide +kernel

end Sweeper.Memory.Back
