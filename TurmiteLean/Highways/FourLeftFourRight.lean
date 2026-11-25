import TurmiteLean.Highways.WordWalker

/-!
Reduced copy of the M5 source file
`/Volumes/TurmiteData/Research/LLRR-area-doubling-20261120/lean/TurmiteLean/Highways/FourLeftFourRight.lean`,
SHA-256 `1f97d7a9762698cc65f2e0e1058cce52db273f63b6840ccea94323ee2e78fadd`.

reduced copy: the declarations below are verbatim; omitted declarations are listed in the integration manifest.

Import line: the source imports `TurmiteLean.Highways.PairedReturns`; this module imports
`TurmiteLean.Highways.WordWalker`, which defines `Word`.
-/

namespace TurmiteLean.Highways.FourLeftFourRight

def word : Word := ⟨[.left,.left,.left,.left,.right,.right,.right,.right], by decide⟩

end TurmiteLean.Highways.FourLeftFourRight
