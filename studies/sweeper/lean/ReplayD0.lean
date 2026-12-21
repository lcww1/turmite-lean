import Sites
namespace Sweeper.Memory.Back
open Shape Band
set_option maxRecDepth 300000
set_option maxHeartbeats 500000000
def positionsD0 : List Slot := [⟨mid,233,47,19⟩,
⟨mid,234,48,20⟩,
⟨mid,235,47,21⟩,
⟨mid,236,46,20⟩,
⟨mid,236,47,19⟩,
⟨mid,236,46,18⟩,
⟨mid,237,47,17⟩,
⟨mid,238,48,18⟩,
⟨mid,239,47,19⟩,
⟨mid,239,46,18⟩,
⟨mid,239,45,19⟩,
⟨mid,238,46,20⟩,
⟨mid,238,47,19⟩,
⟨mid,238,46,18⟩,
⟨mid,238,47,17⟩,
⟨mid,238,46,16⟩,
⟨mid,238,45,17⟩,
⟨mid,238,46,18⟩,
⟨mid,237,47,17⟩,
⟨mid,237,48,18⟩]
theorem okD0 : verify (dSpec (northB 0).length (northP 0)) (dropTile) (downPre) (downPost) positionsD0 := by decide +kernel

end Sweeper.Memory.Back
