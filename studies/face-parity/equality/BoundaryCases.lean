import Growth
open WordAnt
namespace AtlasBridge.Boundary
set_option maxHeartbeats 2000000

theorem exclude_LLLLLLRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.L,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.R,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRLR

theorem exclude_LLLLLLRLRL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.L,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.R,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRLRL

theorem exclude_LLLLLLRRRR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.R,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.L,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRRRR

theorem exclude_LLLLLLRLRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRLRLL

theorem exclude_LLLLLLRRRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRRRRL

theorem exclude_LLLLLLRLRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRLRLLL

theorem exclude_LLLLLLRRRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRRRRLL

theorem exclude_LLLLLLLLLRLLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.L,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.R,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLLRLLR

theorem exclude_LLLLLLRLRLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRLRLLLL

theorem exclude_LLLLLLRRRRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRRRRLLL

theorem exclude_LLLLLLLLLRLLRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.L,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.R,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLLRLLRL

theorem exclude_LLLLLLLLLRLRRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.R,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.L,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLLRLRRR

theorem exclude_LLLLLLLLLRRRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.L,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.R,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLLRRRLR

theorem exclude_LLLLLLLLRLRLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.R,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.L,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLRLRLRR

theorem exclude_LLLLLLLLRRLRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.L,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.R,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLRRLRLR

theorem exclude_LLLLLLLRLRLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.R,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.L,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLRLRLLRR

theorem exclude_LLLLLLLRRLLRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.L,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.R,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLRRLLRLR

theorem exclude_LLLLLLRLRLLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRLRLLLLL

theorem exclude_LLLLLLRLRLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L,.R,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R,.L,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRLRLLLRR

theorem exclude_LLLLLLRRLLLRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.L,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.R,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRRLLLRLR

theorem exclude_LLLLLLRRRRLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRRRRLLLL

theorem exclude_LLLLLRRLLLLRLR : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.L,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.R,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLRRLLLLRLR

theorem exclude_LLLLRRLLLLLRLR : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.L,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.R,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLRRLLLLLRLR

theorem exclude_LLLRRLLLLLLRLR : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.R,.L,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.L,.R,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLRRLLLLLLRLR

theorem exclude_LLLLLLLLLRLLRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.L,.R,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.R,.L,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLLRLLRLL

theorem exclude_LLLLLLLLLRLRRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.R,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.L,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLLRLRRRL

theorem exclude_LLLLLLLLLRRRLRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.L,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.R,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLLRRRLRL

theorem exclude_LLLLLLLLLRRRRRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.R,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.L,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLLRRRRRR

theorem exclude_LLLLLLLLRLRLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.R,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.L,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLRLRLRRL

theorem exclude_LLLLLLLLRRLRLRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.L,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.R,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLRRLRLRL

theorem exclude_LLLLLLLLRRLRRRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.R,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.L,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLRRLRRRR

theorem exclude_LLLLLLLLRRRRLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.R,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.L,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLRRRRLRR

theorem exclude_LLLLLLLRLRLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.R,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.L,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLRLRLLRRL

theorem exclude_LLLLLLLRRLLRLRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.L,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.R,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLRRLLRLRL

theorem exclude_LLLLLLLRRLLRRRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.R,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.L,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLRRLLRRRR

theorem exclude_LLLLLLLRRRRLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L,.R,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R,.L,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLRRRRLLRR

theorem exclude_LLLLLLRLRLLLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L,.L,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R,.R,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRLRLLLLLL

theorem exclude_LLLLLLRLRLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L,.L,.R,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R,.R,.L,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRLRLLLLRR

theorem exclude_LLLLLLRLRLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L,.R,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R,.L,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRLRLLLRRL

theorem exclude_LLLLLLRRLLLRLRL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.L,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.R,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRRLLLRLRL

theorem exclude_LLLLLLRRLLLRRRR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.R,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.L,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRRLLLRRRR

theorem exclude_LLLLLLRRRRLLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L,.L,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R,.R,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRRRRLLLLL

theorem exclude_LLLLLLRRRRLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L,.L,.R,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R,.R,.L,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRRRRLLLRR

theorem exclude_LLLLLRRLLLLRLRL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.L,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.R,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLRRLLLLRLRL

theorem exclude_LLLLLRRLLLLRRRR : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.R,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.L,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLRRLLLLRRRR

theorem exclude_LLLLRRLLLLLRLRL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.L,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.R,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLRRLLLLLRLRL

theorem exclude_LLLLRRLLLLLRRRR : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R,.R,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L,.L,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLRRLLLLLRRRR

theorem exclude_LLLRRLLLLLLLRLR : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLRRLLLLLLLRLR

theorem exclude_LLLRRLLLLLLRLRL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLRRLLLLLLRLRL

theorem exclude_LLLRRLLLLLLRRRR : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLRRLLLLLLRRRR

theorem exclude_LLLLLLLLLRLLRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.L,.R,.L,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.R,.L,.R,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLLRLLRLLL

theorem exclude_LLLLLLLLLRLRRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.R,.R,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.L,.L,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLLRLRRRLL

theorem exclude_LLLLLLLLLRRRLRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.L,.R,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.R,.L,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLLRRRLRLL

theorem exclude_LLLLLLLLLRRRRRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.R,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.L,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLLRRRRRRL

theorem exclude_LLLLLLLLRLRLRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.R,.R,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.L,.L,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLRLRLRRLL

theorem exclude_LLLLLLLLRRLRLRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.L,.R,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.R,.L,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLRRLRLRLL

theorem exclude_LLLLLLLLRRLRRRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.R,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.L,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLRRLRRRRL

theorem exclude_LLLLLLLLRRRRLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.R,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.L,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLLRRRRLRRL

theorem exclude_LLLLLLLRLRLLRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.R,.R,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.L,.L,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLRLRLLRRLL

theorem exclude_LLLLLLLRRLLRLRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.L,.R,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.R,.L,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLRRLLRLRLL

theorem exclude_LLLLLLLRRLLRRRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.R,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.L,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLRRLLRRRRL

theorem exclude_LLLLLLLRRRRLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L,.R,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R,.L,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLLRRRRLLRRL

theorem exclude_LLLLLLRLRLLLLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L,.L,.L,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R,.R,.R,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRLRLLLLLLL

theorem exclude_LLLLLLRLRLLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L,.L,.L,.R,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R,.R,.R,.L,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRLRLLLLLRR

theorem exclude_LLLLLLRLRLLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L,.L,.R,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R,.R,.L,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRLRLLLLRRL

theorem exclude_LLLLLLRLRLLLRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L,.R,.R,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R,.L,.L,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRLRLLLRRLL

theorem exclude_LLLLLLRRLLLRLRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.L,.R,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.R,.L,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRRLLLRLRLL

theorem exclude_LLLLLLRRLLLRRRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.R,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.L,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRRLLLRRRRL

theorem exclude_LLLLLLRRRRLLLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L,.L,.L,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R,.R,.R,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRRRRLLLLLL

theorem exclude_LLLLLLRRRRLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRRRRLLLLRR

theorem exclude_LLLLLLRRRRLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L,.L,.R,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R,.R,.L,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLLRRRRLLLRRL

theorem exclude_LLLLLRRLLLLRLRLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.L,.R,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.R,.L,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLRRLLLLRLRLL

theorem exclude_LLLLLRRLLLLRRRRL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.R,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.L,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLLRRLLLLRRRRL

theorem exclude_LLLLRRLLLLLRLRLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLRRLLLLLRLRLL

theorem exclude_LLLLRRLLLLLRRRRL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLLRRLLLLLRRRRL

theorem exclude_LLLRRLLLLLLLLRLR : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLRRLLLLLLLLRLR

theorem exclude_LLLRRLLLLLLLRLRL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLRRLLLLLLLRLRL

theorem exclude_LLLRRLLLLLLLRRRR : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLRRLLLLLLLRRRR

theorem exclude_LLLRRLLLLLLRLRLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLRRLLLLLLRLRLL

theorem exclude_LLLRRLLLLLLRRRRL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L]) := by
  apply AtlasBridge.Boundary.certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R])
  · funext i; fin_cases i <;> rfl
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.Boundary.exclude_LLLRRLLLLLLRRRRL

open TurmiteLean TurmiteLean.Highways

theorem atlas_LLLLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRLR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRLR

theorem atlas_LLLLLLRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRLRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRLRL

theorem atlas_LLLLLLRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRRR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRRRR

theorem atlas_LLLLLLRLRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRLRLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRLRLL

theorem atlas_LLLLLLRRRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRRRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRRRRL

theorem atlas_LLLLLLRLRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRLRLLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRLRLLL

theorem atlas_LLLLLLRRRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRRRLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRRRRLL

theorem atlas_LLLLLLLLLRLLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRLLR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLLRLLR

theorem atlas_LLLLLLRLRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRLRLLLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRLRLLLL

theorem atlas_LLLLLLRRRRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRRRLLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRRRRLLL

theorem atlas_LLLLLLLLLRLLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRLLRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLLRLLRL

theorem atlas_LLLLLLLLLRLRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRLRRR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLLRLRRR

theorem atlas_LLLLLLLLLRRRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRRLR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLLRRRLR

theorem atlas_LLLLLLLLRLRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRLRLRR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLRLRLRR

theorem atlas_LLLLLLLLRRLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLRLR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLRRLRLR

theorem atlas_LLLLLLLRLRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRLRLLRR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLRLRLLRR

theorem atlas_LLLLLLLRRLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLRLR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLRRLLRLR

theorem atlas_LLLLLLRLRLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRLRLLLLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRLRLLLLL

theorem atlas_LLLLLLRLRLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRLRLLLRR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRLRLLLRR

theorem atlas_LLLLLLRRLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLRLR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRRLLLRLR

theorem atlas_LLLLLLRRRRLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRRRLLLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRRRRLLLL

theorem atlas_LLLLLRRLLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLRLR
#print axioms AtlasBridge.Boundary.atlas_LLLLLRRLLLLRLR

theorem atlas_LLLLRRLLLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLRLR
#print axioms AtlasBridge.Boundary.atlas_LLLLRRLLLLLRLR

theorem atlas_LLLRRLLLLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLRLR
#print axioms AtlasBridge.Boundary.atlas_LLLRRLLLLLLRLR

theorem atlas_LLLLLLLLLRLLRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.left,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRLLRLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLLRLLRLL

theorem atlas_LLLLLLLLLRLRRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRLRRRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLLRLRRRL

theorem atlas_LLLLLLLLLRRRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRRLRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLLRRRLRL

theorem atlas_LLLLLLLLLRRRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRRRRR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLLRRRRRR

theorem atlas_LLLLLLLLRLRLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRLRLRRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLRLRLRRL

theorem atlas_LLLLLLLLRRLRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLRLRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLRRLRLRL

theorem atlas_LLLLLLLLRRLRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLRRRR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLRRLRRRR

theorem atlas_LLLLLLLLRRRRLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRRRLRR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLRRRRLRR

theorem atlas_LLLLLLLRLRLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRLRLLRRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLRLRLLRRL

theorem atlas_LLLLLLLRRLLRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLRLRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLRRLLRLRL

theorem atlas_LLLLLLLRRLLRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLRRRR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLRRLLRRRR

theorem atlas_LLLLLLLRRRRLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRRRLLRR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLRRRRLLRR

theorem atlas_LLLLLLRLRLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRLRLLLLLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRLRLLLLLL

theorem atlas_LLLLLLRLRLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRLRLLLLRR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRLRLLLLRR

theorem atlas_LLLLLLRLRLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRLRLLLRRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRLRLLLRRL

theorem atlas_LLLLLLRRLLLRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLRLRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRRLLLRLRL

theorem atlas_LLLLLLRRLLLRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLRRRR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRRLLLRRRR

theorem atlas_LLLLLLRRRRLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRRRLLLLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRRRRLLLLL

theorem atlas_LLLLLLRRRRLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRRRLLLRR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRRRRLLLRR

theorem atlas_LLLLLRRLLLLRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLRLRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLRRLLLLRLRL

theorem atlas_LLLLLRRLLLLRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLRRRR
#print axioms AtlasBridge.Boundary.atlas_LLLLLRRLLLLRRRR

theorem atlas_LLLLRRLLLLLRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLRLRL
#print axioms AtlasBridge.Boundary.atlas_LLLLRRLLLLLRLRL

theorem atlas_LLLLRRLLLLLRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLRRRR
#print axioms AtlasBridge.Boundary.atlas_LLLLRRLLLLLRRRR

theorem atlas_LLLRRLLLLLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLLRLR
#print axioms AtlasBridge.Boundary.atlas_LLLRRLLLLLLLRLR

theorem atlas_LLLRRLLLLLLRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLRLRL
#print axioms AtlasBridge.Boundary.atlas_LLLRRLLLLLLRLRL

theorem atlas_LLLRRLLLLLLRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLRRRR
#print axioms AtlasBridge.Boundary.atlas_LLLRRLLLLLLRRRR

theorem atlas_LLLLLLLLLRLLRLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.left,.right,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRLLRLLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLLRLLRLLL

theorem atlas_LLLLLLLLLRLRRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRLRRRLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLLRLRRRLL

theorem atlas_LLLLLLLLLRRRLRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.left,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRRLRLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLLRRRLRLL

theorem atlas_LLLLLLLLLRRRRRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLLRRRRRRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLLRRRRRRL

theorem atlas_LLLLLLLLRLRLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRLRLRRLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLRLRLRRLL

theorem atlas_LLLLLLLLRRLRLRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLRLRLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLRRLRLRLL

theorem atlas_LLLLLLLLRRLRRRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.right,.right,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRLRRRRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLRRLRRRRL

theorem atlas_LLLLLLLLRRRRLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLLRRRRLRRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLLRRRRLRRL

theorem atlas_LLLLLLLRLRLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRLRLLRRLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLRLRLLRRLL

theorem atlas_LLLLLLLRRLLRLRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.left,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLRLRLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLRRLLRLRLL

theorem atlas_LLLLLLLRRLLRRRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.right,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRLLRRRRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLRRLLRRRRL

theorem atlas_LLLLLLLRRRRLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLLRRRRLLRRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLLRRRRLLRRL

theorem atlas_LLLLLLRLRLLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRLRLLLLLLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRLRLLLLLLL

theorem atlas_LLLLLLRLRLLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRLRLLLLLRR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRLRLLLLLRR

theorem atlas_LLLLLLRLRLLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRLRLLLLRRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRLRLLLLRRL

theorem atlas_LLLLLLRLRLLLRRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left,.left,.right,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRLRLLLRRLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRLRLLLRRLL

theorem atlas_LLLLLLRRLLLRLRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.left,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLRLRLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRRLLLRLRLL

theorem atlas_LLLLLLRRLLLRRRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRLLLRRRRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRRLLLRRRRL

theorem atlas_LLLLLLRRRRLLLLLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.left,.left,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRRRLLLLLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRRRRLLLLLL

theorem atlas_LLLLLLRRRRLLLLRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.left,.left,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRRRLLLLRR
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRRRRLLLLRR

theorem atlas_LLLLLLRRRRLLLRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.left,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLLRRRRLLLRRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLLRRRRLLLRRL

theorem atlas_LLLLLRRLLLLRLRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.left,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLRLRLL
#print axioms AtlasBridge.Boundary.atlas_LLLLLRRLLLLRLRLL

theorem atlas_LLLLLRRLLLLRRRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.right,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLLRRLLLLRRRRL
#print axioms AtlasBridge.Boundary.atlas_LLLLLRRLLLLRRRRL

theorem atlas_LLLLRRLLLLLRLRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLRLRLL
#print axioms AtlasBridge.Boundary.atlas_LLLLRRLLLLLRLRLL

theorem atlas_LLLLRRLLLLLRRRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLLRRLLLLLRRRRL
#print axioms AtlasBridge.Boundary.atlas_LLLLRRLLLLLRRRRL

theorem atlas_LLLRRLLLLLLLLRLR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLLLRLR
#print axioms AtlasBridge.Boundary.atlas_LLLRRLLLLLLLLRLR

theorem atlas_LLLRRLLLLLLLRLRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLLRLRL
#print axioms AtlasBridge.Boundary.atlas_LLLRRLLLLLLLRLRL

theorem atlas_LLLRRLLLLLLLRRRR :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLLRRRR
#print axioms AtlasBridge.Boundary.atlas_LLLRRLLLLLLLRRRR

theorem atlas_LLLRRLLLLLLRLRLL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLRLRLL
#print axioms AtlasBridge.Boundary.atlas_LLLRRLLLLLLRLRLL

theorem atlas_LLLRRLLLLLLRRRRL :
    ¬ TranslatedTail (fun t => (orbit ⟨[.left,.left,.left,.right,.right,.left,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left], by decide⟩ t).cell) :=
  transfer _ exclude_LLLRRLLLLLLRRRRL
#print axioms AtlasBridge.Boundary.atlas_LLLRRLLLLLLRRRRL

end AtlasBridge.Boundary
