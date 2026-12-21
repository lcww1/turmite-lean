import Scan
namespace Sweeper.Memory.Affine.Census
set_option maxRecDepth 300000
set_option maxHeartbeats 200000000
def long0 : List Arc := [
  ⟨⟨0,225⟩,⟨48,2093⟩⟩,
  ⟨⟨0,82⟩,⟨48,1926⟩⟩,
  ⟨⟨0,-180⟩,⟨48,1864⟩⟩,
  ⟨⟨0,-170⟩,⟨48,1850⟩⟩,
  ⟨⟨0,-102⟩,⟨48,1790⟩⟩,
  ⟨⟨0,-105⟩,⟨48,1767⟩⟩,
  ⟨⟨0,-104⟩,⟨48,1764⟩⟩,
  ⟨⟨-24,-995⟩,⟨48,1761⟩⟩,
  ⟨⟨0,-212⟩,⟨48,1760⟩⟩,
  ⟨⟨0,-201⟩,⟨48,1759⟩⟩,
  ⟨⟨-24,-1034⟩,⟨48,1746⟩⟩,
  ⟨⟨-24,-1003⟩,⟨48,1745⟩⟩,
  ⟨⟨-24,-1004⟩,⟨48,1744⟩⟩,
  ⟨⟨0,-169⟩,⟨48,1723⟩⟩,
  ⟨⟨-24,-820⟩,⟨48,1712⟩⟩]
theorem fromWalk0 : recovered 0 = long0 := by decide +kernel
end Sweeper.Memory.Affine.Census
