import TurmiteLean.Highways.GrowingStrips.VisitBound
import TurmiteLean.Highways.GrowingStrips.Sharp
import TurmiteLean.Highways.GrowingStrips.Separation
import TurmiteLean.Highways.GrowingStrips.OppositeFrontiers
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRLRLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLLRLLRLLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLLLLLRRLRLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLLLLLRL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLLLLLLRRLRLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLLRLLRRLRLLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRLRLLLLRLRL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LRRLLRLRLLLLR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLLLLLLLRRLRLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLLLRRRRLRLLLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRLRLLLLRLRLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRLR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRRL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LRRLLLRLLLLLLR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LRRLLRLRLRLLLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLLLLLLLLRRLRLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLLLLRLLRRLLLLR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLLRLLRRLRLLLLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRLLLRLLLRLRRL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRLRLLLLRLRLLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRLRLLLLRLRLLR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRLRRLRLLLLRRL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLLLLLRLLLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLLLLLRLLLR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLLLLLRLRRR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLLLLRLLLLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLLLLRLLLLR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLLLLRLLRRR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRLLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRLLR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRLRL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRLRR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRRLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRRLR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRRRL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRRRR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LRRLLRLRLLRLRRL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLLLLLLLLLRRLRLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLLLLLLLRRLLRLLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLLLLRLLRRLLLLRL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLLRLLRRRLRRLLLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLLRLRLLLLRLLRLR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLLRLRLLRRRRLLLR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLLRLRLLRRRRLLRL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLLRLRRLLLRLLLLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRLRLLLLRLRLLLR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRLRLLLLRLRLLRR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRLRLLRRLLLLLRL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRLRLLRRLLLLLRR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLLLLLRLLLLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLLLLRLLRLLR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLLLLRLLRRRR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLLLLRRRLLLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRLLLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRLLLR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRLLRL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRLLRR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRLRLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRLRLR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRLRRR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRRLRR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRRRLL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRRRLR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRRRRL
import TurmiteLean.Highways.GrowingStrips.Witnesses.LLRRRLRRRLRRRRRR
import TurmiteLean.Highways.GrowingStrips.Witnesses.LRRLLRLRLLRRRLLR

/-! Blank-start atlas rules with verified expanding strip certificates.
Each terminal seed tape also witnesses that its opening length is sharp. -/
namespace TurmiteLean.Highways.GrowingStrips

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

namespace Witness.LLRLRLL
private theorem sharp : Sharp family :=
  ⟨entryTape,49,11,entry,by decide +kernel⟩
end Witness.LLRLRLL

namespace Witness.LLLRLLRLLL
private theorem sharp : Sharp family :=
  ⟨entryTape,66,45,entry,by decide +kernel⟩
end Witness.LLLRLLRLLL

namespace Witness.LLLLLLRRLRLL
private theorem sharp : Sharp family :=
  ⟨entryTape,10,6,entry,by decide +kernel⟩
end Witness.LLLLLLRRLRLL

namespace Witness.LLRRRLLLLLRL
private theorem sharp : Sharp family :=
  ⟨entryTape,41,36,entry,by decide +kernel⟩
end Witness.LLRRRLLLLLRL

namespace Witness.LLRRRLRRRLRR
private theorem sharp : Sharp family :=
  ⟨entryTape,55,27,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRR

namespace Witness.LLLLLLLRRLRLL
private theorem sharp : Sharp family :=
  ⟨entryTape,10,6,entry,by decide +kernel⟩
end Witness.LLLLLLLRRLRLL

namespace Witness.LLLRLLRRLRLLL
private theorem sharp : Sharp family :=
  ⟨entryTape,82,49,entry,by decide +kernel⟩
end Witness.LLLRLLRRLRLLL

namespace Witness.LLRLRLLLLRLRL
private theorem sharp : Sharp family :=
  ⟨entryTape,47,16,entry,by decide +kernel⟩
end Witness.LLRLRLLLLRLRL

namespace Witness.LLRRRLRRRLRRR
private theorem sharp : Sharp family :=
  ⟨entryTape,12,8,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRR

namespace Witness.LRRLLRLRLLLLR
private theorem sharp : Sharp family :=
  ⟨entryTape,66,42,entry,by decide +kernel⟩
end Witness.LRRLLRLRLLLLR

namespace Witness.LLLLLLLLRRLRLL
private theorem sharp : Sharp family :=
  ⟨entryTape,10,6,entry,by decide +kernel⟩
end Witness.LLLLLLLLRRLRLL

namespace Witness.LLLLRRRRLRLLLL
private theorem sharp : Sharp family :=
  ⟨entryTape,45,39,entry,by decide +kernel⟩
end Witness.LLLLRRRRLRLLLL

namespace Witness.LLRLRLLLLRLRLL
private theorem sharp : Sharp family :=
  ⟨entryTape,49,11,entry,by decide +kernel⟩
end Witness.LLRLRLLLLRLRLL

namespace Witness.LLRRRLRRRLRRLL
private theorem sharp : Sharp family :=
  ⟨entryTape,28,28,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRLL

namespace Witness.LLRRRLRRRLRRLR
private theorem sharp : Sharp family :=
  ⟨entryTape,35,50,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRLR

namespace Witness.LLRRRLRRRLRRRL
private theorem sharp : Sharp family :=
  ⟨entryTape,55,39,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRRL

namespace Witness.LRRLLLRLLLLLLR
private theorem sharp : Sharp family :=
  ⟨entryTape,11,9,entry,by decide +kernel⟩
end Witness.LRRLLLRLLLLLLR

namespace Witness.LRRLLRLRLRLLLL
private theorem sharp : Sharp family :=
  ⟨entryTape,229,85,entry,by decide +kernel⟩
end Witness.LRRLLRLRLRLLLL

namespace Witness.LLLLLLLLLRRLRLL
private theorem sharp : Sharp family :=
  ⟨entryTape,10,6,entry,by decide +kernel⟩
end Witness.LLLLLLLLLRRLRLL

namespace Witness.LLLLLRLLRRLLLLR
private theorem sharp : Sharp family :=
  ⟨entryTape,35,25,entry,by decide +kernel⟩
end Witness.LLLLLRLLRRLLLLR

namespace Witness.LLLRLLRRLRLLLLL
private theorem sharp : Sharp family :=
  ⟨entryTape,134,58,entry,by decide +kernel⟩
end Witness.LLLRLLRRLRLLLLL

namespace Witness.LLRLLLRLLLRLRRL
private theorem sharp : Sharp family :=
  ⟨entryTape,16,5,entry,by decide +kernel⟩
end Witness.LLRLLLRLLLRLRRL

namespace Witness.LLRLRLLLLRLRLLL
private theorem sharp : Sharp family :=
  ⟨entryTape,85,32,entry,by decide +kernel⟩
end Witness.LLRLRLLLLRLRLLL

namespace Witness.LLRLRLLLLRLRLLR
private theorem sharp : Sharp family :=
  ⟨entryTape,58,17,entry,by decide +kernel⟩
end Witness.LLRLRLLLLRLRLLR

namespace Witness.LLRLRRLRLLLLRRL
private theorem sharp : Sharp family :=
  ⟨entryTape,21,29,entry,by decide +kernel⟩
end Witness.LLRLRRLRLLLLRRL

namespace Witness.LLRRRLLLLLRLLLL
private theorem sharp : Sharp family :=
  ⟨entryTape,89,62,entry,by decide +kernel⟩
end Witness.LLRRRLLLLLRLLLL

namespace Witness.LLRRRLLLLLRLLLR
private theorem sharp : Sharp family :=
  ⟨entryTape,17,9,entry,by decide +kernel⟩
end Witness.LLRRRLLLLLRLLLR

namespace Witness.LLRRRLLLLLRLRRR
private theorem sharp : Sharp family :=
  ⟨entryTape,151,97,entry,by decide +kernel⟩
end Witness.LLRRRLLLLLRLRRR

namespace Witness.LLRRRLLLLRLLLLL
private theorem sharp : Sharp family :=
  ⟨entryTape,48,23,entry,by decide +kernel⟩
end Witness.LLRRRLLLLRLLLLL

namespace Witness.LLRRRLLLLRLLLLR
private theorem sharp : Sharp family :=
  ⟨entryTape,23,7,entry,by decide +kernel⟩
end Witness.LLRRRLLLLRLLLLR

namespace Witness.LLRRRLLLLRLLRRR
private theorem sharp : Sharp family :=
  ⟨entryTape,38,24,entry,by decide +kernel⟩
end Witness.LLRRRLLLLRLLRRR

namespace Witness.LLRRRLRRRLRRLLL
private theorem sharp : Sharp family :=
  ⟨entryTape,19,7,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRLLL

namespace Witness.LLRRRLRRRLRRLLR
private theorem sharp : Sharp family :=
  ⟨entryTape,44,46,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRLLR

namespace Witness.LLRRRLRRRLRRLRL
private theorem sharp : Sharp family :=
  ⟨entryTape,70,65,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRLRL

namespace Witness.LLRRRLRRRLRRLRR
private theorem sharp : Sharp family :=
  ⟨entryTape,37,29,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRLRR

namespace Witness.LLRRRLRRRLRRRLL
private theorem sharp : Sharp family :=
  ⟨entryTape,28,25,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRRLL

namespace Witness.LLRRRLRRRLRRRLR
private theorem sharp : Sharp family :=
  ⟨entryTape,37,27,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRRLR

namespace Witness.LLRRRLRRRLRRRRL
private theorem sharp : Sharp family :=
  ⟨entryTape,63,60,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRRRL

namespace Witness.LLRRRLRRRLRRRRR
private theorem sharp : Sharp family :=
  ⟨entryTape,31,29,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRRRR

namespace Witness.LRRLLRLRLLRLRRL
private theorem sharp : Sharp family :=
  ⟨entryTape,87,79,entry,by decide +kernel⟩
end Witness.LRRLLRLRLLRLRRL

namespace Witness.LLLLLLLLLLRRLRLL
private theorem sharp : Sharp family :=
  ⟨entryTape,10,6,entry,by decide +kernel⟩
end Witness.LLLLLLLLLLRRLRLL

namespace Witness.LLLLLLLLRRLLRLLL
private theorem sharp : Sharp family :=
  ⟨entryTape,9,10,entry,by decide +kernel⟩
end Witness.LLLLLLLLRRLLRLLL

namespace Witness.LLLLLRLLRRLLLLRL
private theorem sharp : Sharp family :=
  ⟨entryTape,31,26,entry,by decide +kernel⟩
end Witness.LLLLLRLLRRLLLLRL

namespace Witness.LLLRLLRRRLRRLLLL
private theorem sharp : Sharp family :=
  ⟨entryTape,71,21,entry,by decide +kernel⟩
end Witness.LLLRLLRRRLRRLLLL

namespace Witness.LLLRLRLLLLRLLRLR
private theorem sharp : Sharp family :=
  ⟨entryTape,52,74,entry,by decide +kernel⟩
end Witness.LLLRLRLLLLRLLRLR

namespace Witness.LLLRLRLLRRRRLLLR
private theorem sharp : Sharp family :=
  ⟨entryTape,51,56,entry,by decide +kernel⟩
end Witness.LLLRLRLLRRRRLLLR

namespace Witness.LLLRLRLLRRRRLLRL
private theorem sharp : Sharp family :=
  ⟨entryTape,53,67,entry,by decide +kernel⟩
end Witness.LLLRLRLLRRRRLLRL

namespace Witness.LLLRLRRLLLRLLLLL
private theorem sharp : Sharp family :=
  ⟨entryTape,59,76,entry,by decide +kernel⟩
end Witness.LLLRLRRLLLRLLLLL

namespace Witness.LLRLRLLLLRLRLLLR
private theorem sharp : Sharp family :=
  ⟨entryTape,42,20,entry,by decide +kernel⟩
end Witness.LLRLRLLLLRLRLLLR

namespace Witness.LLRLRLLLLRLRLLRR
private theorem sharp : Sharp family :=
  ⟨entryTape,72,24,entry,by decide +kernel⟩
end Witness.LLRLRLLLLRLRLLRR

namespace Witness.LLRLRLLRRLLLLLRL
private theorem sharp : Sharp family :=
  ⟨entryTape,40,22,entry,by decide +kernel⟩
end Witness.LLRLRLLRRLLLLLRL

namespace Witness.LLRLRLLRRLLLLLRR
private theorem sharp : Sharp family :=
  ⟨entryTape,41,11,entry,by decide +kernel⟩
end Witness.LLRLRLLRRLLLLLRR

namespace Witness.LLRRRLLLLLRLLLLL
private theorem sharp : Sharp family :=
  ⟨entryTape,46,34,entry,by decide +kernel⟩
end Witness.LLRRRLLLLLRLLLLL

namespace Witness.LLRRRLLLLRLLRLLR
private theorem sharp : Sharp family :=
  ⟨entryTape,37,58,entry,by decide +kernel⟩
end Witness.LLRRRLLLLRLLRLLR

namespace Witness.LLRRRLLLLRLLRRRR
private theorem sharp : Sharp family :=
  ⟨entryTape,24,32,entry,by decide +kernel⟩
end Witness.LLRRRLLLLRLLRRRR

namespace Witness.LLRRRLLLLRRRLLLL
private theorem sharp : Sharp family :=
  ⟨entryTape,14,7,entry,by decide +kernel⟩
end Witness.LLRRRLLLLRRRLLLL

namespace Witness.LLRRRLRRRLRRLLLL
private theorem sharp : Sharp family :=
  ⟨entryTape,71,53,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRLLLL

namespace Witness.LLRRRLRRRLRRLLLR
private theorem sharp : Sharp family :=
  ⟨entryTape,47,44,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRLLLR

namespace Witness.LLRRRLRRRLRRLLRL
private theorem sharp : Sharp family :=
  ⟨entryTape,23,13,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRLLRL

namespace Witness.LLRRRLRRRLRRLLRR
private theorem sharp : Sharp family :=
  ⟨entryTape,12,7,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRLLRR

namespace Witness.LLRRRLRRRLRRLRLL
private theorem sharp : Sharp family :=
  ⟨entryTape,25,24,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRLRLL

namespace Witness.LLRRRLRRRLRRLRLR
private theorem sharp : Sharp family :=
  ⟨entryTape,11,6,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRLRLR

namespace Witness.LLRRRLRRRLRRLRRR
private theorem sharp : Sharp family :=
  ⟨entryTape,35,46,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRLRRR

namespace Witness.LLRRRLRRRLRRRLRR
private theorem sharp : Sharp family :=
  ⟨entryTape,65,75,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRRLRR

namespace Witness.LLRRRLRRRLRRRRLL
private theorem sharp : Sharp family :=
  ⟨entryTape,67,64,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRRRLL

namespace Witness.LLRRRLRRRLRRRRLR
private theorem sharp : Sharp family :=
  ⟨entryTape,73,71,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRRRLR

namespace Witness.LLRRRLRRRLRRRRRL
private theorem sharp : Sharp family :=
  ⟨entryTape,65,60,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRRRRL

namespace Witness.LLRRRLRRRLRRRRRR
private theorem sharp : Sharp family :=
  ⟨entryTape,41,38,entry,by decide +kernel⟩
end Witness.LLRRRLRRRLRRRRRR

namespace Witness.LRRLLRLRLLRRRLLR
private theorem sharp : Sharp family :=
  ⟨entryTape,127,61,entry,by decide +kernel⟩
end Witness.LRRLLRLRLLRRRLLR

private def sharpAtlas : List { f : Family // Sharp f } := [
  ⟨Witness.LLRLRLL.family,Witness.LLRLRLL.sharp⟩,
  ⟨Witness.LLLRLLRLLL.family,Witness.LLLRLLRLLL.sharp⟩,
  ⟨Witness.LLLLLLRRLRLL.family,Witness.LLLLLLRRLRLL.sharp⟩,
  ⟨Witness.LLRRRLLLLLRL.family,Witness.LLRRRLLLLLRL.sharp⟩,
  ⟨Witness.LLRRRLRRRLRR.family,Witness.LLRRRLRRRLRR.sharp⟩,
  ⟨Witness.LLLLLLLRRLRLL.family,Witness.LLLLLLLRRLRLL.sharp⟩,
  ⟨Witness.LLLRLLRRLRLLL.family,Witness.LLLRLLRRLRLLL.sharp⟩,
  ⟨Witness.LLRLRLLLLRLRL.family,Witness.LLRLRLLLLRLRL.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRR.family,Witness.LLRRRLRRRLRRR.sharp⟩,
  ⟨Witness.LRRLLRLRLLLLR.family,Witness.LRRLLRLRLLLLR.sharp⟩,
  ⟨Witness.LLLLLLLLRRLRLL.family,Witness.LLLLLLLLRRLRLL.sharp⟩,
  ⟨Witness.LLLLRRRRLRLLLL.family,Witness.LLLLRRRRLRLLLL.sharp⟩,
  ⟨Witness.LLRLRLLLLRLRLL.family,Witness.LLRLRLLLLRLRLL.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRLL.family,Witness.LLRRRLRRRLRRLL.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRLR.family,Witness.LLRRRLRRRLRRLR.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRRL.family,Witness.LLRRRLRRRLRRRL.sharp⟩,
  ⟨Witness.LRRLLLRLLLLLLR.family,Witness.LRRLLLRLLLLLLR.sharp⟩,
  ⟨Witness.LRRLLRLRLRLLLL.family,Witness.LRRLLRLRLRLLLL.sharp⟩,
  ⟨Witness.LLLLLLLLLRRLRLL.family,Witness.LLLLLLLLLRRLRLL.sharp⟩,
  ⟨Witness.LLLLLRLLRRLLLLR.family,Witness.LLLLLRLLRRLLLLR.sharp⟩,
  ⟨Witness.LLLRLLRRLRLLLLL.family,Witness.LLLRLLRRLRLLLLL.sharp⟩,
  ⟨Witness.LLRLLLRLLLRLRRL.family,Witness.LLRLLLRLLLRLRRL.sharp⟩,
  ⟨Witness.LLRLRLLLLRLRLLL.family,Witness.LLRLRLLLLRLRLLL.sharp⟩,
  ⟨Witness.LLRLRLLLLRLRLLR.family,Witness.LLRLRLLLLRLRLLR.sharp⟩,
  ⟨Witness.LLRLRRLRLLLLRRL.family,Witness.LLRLRRLRLLLLRRL.sharp⟩,
  ⟨Witness.LLRRRLLLLLRLLLL.family,Witness.LLRRRLLLLLRLLLL.sharp⟩,
  ⟨Witness.LLRRRLLLLLRLLLR.family,Witness.LLRRRLLLLLRLLLR.sharp⟩,
  ⟨Witness.LLRRRLLLLLRLRRR.family,Witness.LLRRRLLLLLRLRRR.sharp⟩,
  ⟨Witness.LLRRRLLLLRLLLLL.family,Witness.LLRRRLLLLRLLLLL.sharp⟩,
  ⟨Witness.LLRRRLLLLRLLLLR.family,Witness.LLRRRLLLLRLLLLR.sharp⟩,
  ⟨Witness.LLRRRLLLLRLLRRR.family,Witness.LLRRRLLLLRLLRRR.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRLLL.family,Witness.LLRRRLRRRLRRLLL.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRLLR.family,Witness.LLRRRLRRRLRRLLR.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRLRL.family,Witness.LLRRRLRRRLRRLRL.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRLRR.family,Witness.LLRRRLRRRLRRLRR.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRRLL.family,Witness.LLRRRLRRRLRRRLL.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRRLR.family,Witness.LLRRRLRRRLRRRLR.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRRRL.family,Witness.LLRRRLRRRLRRRRL.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRRRR.family,Witness.LLRRRLRRRLRRRRR.sharp⟩,
  ⟨Witness.LRRLLRLRLLRLRRL.family,Witness.LRRLLRLRLLRLRRL.sharp⟩,
  ⟨Witness.LLLLLLLLLLRRLRLL.family,Witness.LLLLLLLLLLRRLRLL.sharp⟩,
  ⟨Witness.LLLLLLLLRRLLRLLL.family,Witness.LLLLLLLLRRLLRLLL.sharp⟩,
  ⟨Witness.LLLLLRLLRRLLLLRL.family,Witness.LLLLLRLLRRLLLLRL.sharp⟩,
  ⟨Witness.LLLRLLRRRLRRLLLL.family,Witness.LLLRLLRRRLRRLLLL.sharp⟩,
  ⟨Witness.LLLRLRLLLLRLLRLR.family,Witness.LLLRLRLLLLRLLRLR.sharp⟩,
  ⟨Witness.LLLRLRLLRRRRLLLR.family,Witness.LLLRLRLLRRRRLLLR.sharp⟩,
  ⟨Witness.LLLRLRLLRRRRLLRL.family,Witness.LLLRLRLLRRRRLLRL.sharp⟩,
  ⟨Witness.LLLRLRRLLLRLLLLL.family,Witness.LLLRLRRLLLRLLLLL.sharp⟩,
  ⟨Witness.LLRLRLLLLRLRLLLR.family,Witness.LLRLRLLLLRLRLLLR.sharp⟩,
  ⟨Witness.LLRLRLLLLRLRLLRR.family,Witness.LLRLRLLLLRLRLLRR.sharp⟩,
  ⟨Witness.LLRLRLLRRLLLLLRL.family,Witness.LLRLRLLRRLLLLLRL.sharp⟩,
  ⟨Witness.LLRLRLLRRLLLLLRR.family,Witness.LLRLRLLRRLLLLLRR.sharp⟩,
  ⟨Witness.LLRRRLLLLLRLLLLL.family,Witness.LLRRRLLLLLRLLLLL.sharp⟩,
  ⟨Witness.LLRRRLLLLRLLRLLR.family,Witness.LLRRRLLLLRLLRLLR.sharp⟩,
  ⟨Witness.LLRRRLLLLRLLRRRR.family,Witness.LLRRRLLLLRLLRRRR.sharp⟩,
  ⟨Witness.LLRRRLLLLRRRLLLL.family,Witness.LLRRRLLLLRRRLLLL.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRLLLL.family,Witness.LLRRRLRRRLRRLLLL.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRLLLR.family,Witness.LLRRRLRRRLRRLLLR.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRLLRL.family,Witness.LLRRRLRRRLRRLLRL.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRLLRR.family,Witness.LLRRRLRRRLRRLLRR.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRLRLL.family,Witness.LLRRRLRRRLRRLRLL.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRLRLR.family,Witness.LLRRRLRRRLRRLRLR.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRLRRR.family,Witness.LLRRRLRRRLRRLRRR.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRRLRR.family,Witness.LLRRRLRRRLRRRLRR.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRRRLL.family,Witness.LLRRRLRRRLRRRRLL.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRRRLR.family,Witness.LLRRRLRRRLRRRRLR.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRRRRL.family,Witness.LLRRRLRRRLRRRRRL.sharp⟩,
  ⟨Witness.LLRRRLRRRLRRRRRR.family,Witness.LLRRRLRRRLRRRRRR.sharp⟩,
  ⟨Witness.LRRLLRLRLLRRRLLR.family,Witness.LRRLLRLRLLRRRLLR.sharp⟩]

def atlas : List Family := sharpAtlas.map Subtype.val

def findFamily (literal : String) := atlas.find? (fun f => f.spelling=literal)

theorem atlas_size : atlas.length=69 := by decide
theorem atlas_distinct : (atlas.map Family.spelling).Nodup := by decide +kernel

def openings := (atlas.map (fun f => f.strip.opening.turns)).eraseDups

theorem openings_count : openings.length=68 := by decide +kernel

theorem openings_prefix_free {p q : List Rotor} (hp : p ∈ openings) (hq : q ∈ openings)
    (pre : p <+: q) : p=q := by
  have all : openings.all (fun a => openings.all (fun b => a == b || !a.isPrefixOf b)) = true := by decide +kernel
  have pair := List.all_eq_true.mp (List.all_eq_true.mp all p hp) q hq
  simpa [List.isPrefixOf_iff_prefix.mpr pre] using pair

theorem atlas_sharp {f : Family} (member : f ∈ atlas) : Sharp f := by
  obtain ⟨v,_,rfl⟩ := List.mem_map.mp member
  exact v.property

/-- The repeatable crossing times, in chronological order within one sweep. -/
def passTimes (f : Family) : List Nat := f.strip.script.filterMap (fun c =>
  match c with | .walk _ => none | .pass _ _ t _ => some t)

def increment48 := atlas.filter (fun f => f.strip.increment == 48)

theorem increment48_count : increment48.length=25 := by decide +kernel

theorem increment48_passes {f : Family} (h : f ∈ increment48) :
    (passTimes f).length=8 ∧ (passTimes f).count 4=7 ∧ (passTimes f).count 20=1 := by
  have all : increment48.all (fun g => decide ((passTimes g).length=8 ∧
      (passTimes g).count 4=7 ∧ (passTimes g).count 20=1)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp all f h)

end TurmiteLean.Highways.GrowingStrips
