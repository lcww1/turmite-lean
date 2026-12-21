import Sites
namespace Sweeper.Memory.Back
open Shape Band
set_option maxRecDepth 300000
set_option maxHeartbeats 500000000
def positionsD2 : List Slot := [⟨mid,213,45,19⟩,
⟨mid,214,46,20⟩,
⟨mid,215,45,21⟩,
⟨mid,216,44,20⟩,
⟨mid,216,45,19⟩,
⟨mid,216,44,18⟩,
⟨mid,217,45,17⟩,
⟨mid,218,46,18⟩,
⟨mid,219,45,19⟩,
⟨mid,219,44,18⟩,
⟨mid,219,43,19⟩,
⟨mid,218,44,20⟩,
⟨mid,218,45,19⟩,
⟨mid,218,44,18⟩,
⟨mid,218,45,17⟩,
⟨mid,218,44,16⟩,
⟨mid,218,43,17⟩,
⟨mid,218,44,18⟩,
⟨mid,217,45,17⟩,
⟨mid,217,46,18⟩]
theorem okD2 : verify (dSpec (northB 2).length (northP 2)) (dropTile) (downPre) (downPost) positionsD2 := by decide +kernel

end Sweeper.Memory.Back
