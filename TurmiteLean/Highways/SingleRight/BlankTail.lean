import TurmiteLean.Highways.SingleRight.AffineObserve
import TurmiteLean.Highways.SingleRight.AffineReplay.Part00
import TurmiteLean.Highways.SingleRight.AffineReplay.Part01
import TurmiteLean.Highways.SingleRight.AffineReplay.Part02
import TurmiteLean.Highways.SingleRight.AffineReplay.Part03
import TurmiteLean.Highways.SingleRight.AffineReplay.Part04
import TurmiteLean.Highways.SingleRight.AffineReplay.Part05
import TurmiteLean.Highways.SingleRight.AffineReplay.Part06
import TurmiteLean.Highways.SingleRight.AffineReplay.Part07
import TurmiteLean.Highways.SingleRight.AffineReplay.Part08
import TurmiteLean.Highways.SingleRight.AffineReplay.Part09
import TurmiteLean.Highways.SingleRight.AffineReplay.Part10
import TurmiteLean.Highways.SingleRight.AffineReplay.Part11
import TurmiteLean.Highways.SingleRight.AffineReplay.Part12
import TurmiteLean.Highways.SingleRight.AffineReplay.Part13
import TurmiteLean.Highways.SingleRight.AffineReplay.Part14
import TurmiteLean.Highways.SingleRight.AffineReplay.Part15
import TurmiteLean.Highways.SingleRight.AffineReplay.Part16
import TurmiteLean.Highways.SingleRight.AffineReplay.Part17
import TurmiteLean.Highways.SingleRight.AffineReplay.Part18
import TurmiteLean.Highways.SingleRight.AffineReplay.Part19
import TurmiteLean.Highways.SingleRight.AffineReplay.Part20
import TurmiteLean.Highways.SingleRight.AffineReplay.Part21
import TurmiteLean.Highways.SingleRight.AffineReplay.Part22
import TurmiteLean.Highways.SingleRight.AffineReplay.Part23
import TurmiteLean.Highways.SingleRight.AffineReplay.Part24
import TurmiteLean.Highways.SingleRight.AffineReplay.Part25
import TurmiteLean.Highways.SingleRight.AffineReplay.Part26
import TurmiteLean.Highways.SingleRight.AffineReplay.Part27
import TurmiteLean.Highways.SingleRight.AffineReplay.Part28
import TurmiteLean.Highways.SingleRight.AffineReplay.Part29
import TurmiteLean.Highways.SingleRight.AffineReplay.Part30
import TurmiteLean.Highways.SingleRight.AffineReplay.Part31
import TurmiteLean.Highways.SingleRight.AffineReplay.Part32
import TurmiteLean.Highways.SingleRight.AffineReplay.Part33
import TurmiteLean.Highways.SingleRight.AffineReplay.Part34
import TurmiteLean.Highways.SingleRight.AffineReplay.Part35
import TurmiteLean.Highways.SingleRight.AffineReplay.Part36
import TurmiteLean.Highways.SingleRight.AffineReplay.Part37
import TurmiteLean.Highways.SingleRight.AffineReplay.Part38
import TurmiteLean.Highways.SingleRight.AffineReplay.Part39
import TurmiteLean.Highways.SingleRight.AffineReplay.Part40
import TurmiteLean.Highways.SingleRight.AffineReplay.Part41
import TurmiteLean.Highways.SingleRight.AffineReplay.Part42
import TurmiteLean.Highways.SingleRight.AffineReplay.Part43
import TurmiteLean.Highways.SingleRight.AffineReplay.Part44
import TurmiteLean.Highways.SingleRight.AffineReplay.Part45
import TurmiteLean.Highways.SingleRight.AffineReplay.Part46
import TurmiteLean.Highways.SingleRight.AffineReplay.Part47
import TurmiteLean.Highways.SingleRight.AffineReplay.Part48
import TurmiteLean.Highways.SingleRight.AffineReplay.Part49
import TurmiteLean.Highways.SingleRight.AffineReplay.Part50
import TurmiteLean.Highways.SingleRight.AffineReplay.Part51
import TurmiteLean.Highways.SingleRight.AffineReplay.Part52
import TurmiteLean.Highways.SingleRight.AffineReplay.Part53
import TurmiteLean.Highways.SingleRight.AffineReplay.Part54
import TurmiteLean.Highways.SingleRight.AffineReplay.Part55
import TurmiteLean.Highways.SingleRight.AffineReplay.Part56
import TurmiteLean.Highways.SingleRight.AffineReplay.Part57
import TurmiteLean.Highways.SingleRight.AffineReplay.Part58
import TurmiteLean.Highways.SingleRight.AffineReplay.Part59
import TurmiteLean.Highways.SingleRight.AffineReplay.Part60
import TurmiteLean.Highways.SingleRight.AffineReplay.Part61
import TurmiteLean.Highways.SingleRight.AffineReplay.Part62
import TurmiteLean.Highways.SingleRight.AffineReplay.Part63
import TurmiteLean.Highways.SingleRight.AffineReplay.Part64
import TurmiteLean.Highways.SingleRight.AffineReplay.Part65
import TurmiteLean.Highways.SingleRight.AffineReplay.Part66
import TurmiteLean.Highways.SingleRight.AffineReplay.Part67
import TurmiteLean.Highways.SingleRight.AffineReplay.Part68
import TurmiteLean.Highways.SingleRight.AffineReplay.Part69

/-! One joint derivation from the all-zero tape. The 70 input states are
checked for full equality at every join, including all unobserved cells. -/

namespace TurmiteLean.Highways.SingleRight.Blank

open KernelMachine

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
theorem tailCertificate : Compression.TailCertificate := by
  have joined := (Affine.chain (Affine.chain (Affine.chain (Affine.chain (Affine.chain (Affine.chain srAffine00 srAffine01) (Affine.chain srAffine02 srAffine03)) (Affine.chain (Affine.chain srAffine04 srAffine05) (Affine.chain srAffine06 srAffine07))) (Affine.chain (Affine.chain (Affine.chain srAffine08 srAffine09) (Affine.chain srAffine10 srAffine11)) (Affine.chain (Affine.chain srAffine12 srAffine13) (Affine.chain srAffine14 (Affine.chain srAffine15 srAffine16))))) (Affine.chain (Affine.chain (Affine.chain (Affine.chain srAffine17 srAffine18) (Affine.chain srAffine19 srAffine20)) (Affine.chain (Affine.chain srAffine21 srAffine22) (Affine.chain srAffine23 (Affine.chain srAffine24 srAffine25)))) (Affine.chain (Affine.chain (Affine.chain srAffine26 srAffine27) (Affine.chain srAffine28 srAffine29)) (Affine.chain (Affine.chain srAffine30 srAffine31) (Affine.chain srAffine32 (Affine.chain srAffine33 srAffine34)))))) (Affine.chain (Affine.chain (Affine.chain (Affine.chain (Affine.chain srAffine35 srAffine36) (Affine.chain srAffine37 srAffine38)) (Affine.chain (Affine.chain srAffine39 srAffine40) (Affine.chain srAffine41 srAffine42))) (Affine.chain (Affine.chain (Affine.chain srAffine43 srAffine44) (Affine.chain srAffine45 srAffine46)) (Affine.chain (Affine.chain srAffine47 srAffine48) (Affine.chain srAffine49 (Affine.chain srAffine50 srAffine51))))) (Affine.chain (Affine.chain (Affine.chain (Affine.chain srAffine52 srAffine53) (Affine.chain srAffine54 srAffine55)) (Affine.chain (Affine.chain srAffine56 srAffine57) (Affine.chain srAffine58 (Affine.chain srAffine59 srAffine60)))) (Affine.chain (Affine.chain (Affine.chain srAffine61 srAffine62) (Affine.chain srAffine63 srAffine64)) (Affine.chain (Affine.chain srAffine65 srAffine66) (Affine.chain srAffine67 (Affine.chain srAffine68 srAffine69)))))))
  exact Affine.confirm joined (by decide +kernel)

theorem large (k : Nat) :
    Highway (fun i => orbit (word (688+k)) (47448890655 + 68768320*k + i))
      (56*(690+k)-52) (-2,-2) :=
  Compression.tail tailCertificate k

theorem from690 (n : Nat) (hn : 690 ≤ n) :
    Compression.HasPeriod (n-2) (56*n-52) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 690+k-2 = 688+k by omega]
  exact ⟨_,_,large k⟩

end TurmiteLean.Highways.SingleRight.Blank
