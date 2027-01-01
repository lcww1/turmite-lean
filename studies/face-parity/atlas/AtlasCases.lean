import AtlasBridge
open WordAnt
namespace AtlasBridge
set_option maxHeartbeats 2000000

theorem exclude_LLLRR : Excluded (word [.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRR

theorem exclude_LLLLRR : Excluded (word [.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRR

theorem exclude_LLLRRL : Excluded (word [.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRL

theorem exclude_LLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRR

theorem exclude_LLLLRRL : Excluded (word [.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRL

theorem exclude_LLLRRLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLL

theorem exclude_LLLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L]) (q := 11/18)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRR

theorem exclude_LLLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRL

theorem exclude_LLLLRRLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLL

theorem exclude_LLLRRLLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLL

theorem exclude_LLLLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L]) (q := 44/81)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRR

theorem exclude_LLLLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R]) (q := 11/18)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRL

theorem exclude_LLLLLRRLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLL

theorem exclude_LLLLRRLLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLL

theorem exclude_LLLRRLLLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLL

theorem exclude_LLLLLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L]) (q := 22/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRR

theorem exclude_LLLLLLLRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.R,.L]) (q := 9/10)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRLR

theorem exclude_LLLLLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R]) (q := 44/81)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRL

theorem exclude_LLLLLLRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R]) (q := 11/18)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLL

theorem exclude_LLLLLRRLLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLL

theorem exclude_LLLLLRRLRR : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLRR

theorem exclude_LLLLRRLLLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLL

theorem exclude_LLLLRRLLRR : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLRR

theorem exclude_LLLRRLLLLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLL

theorem exclude_LLLRRLLLRR : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLRR

theorem exclude_LLLLLLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L]) (q := 4/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRR

theorem exclude_LLLLLLLLRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L]) (q := 9/11)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRLR

theorem exclude_LLLLLLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R]) (q := 22/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRL

theorem exclude_LLLLLLLRLRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R]) (q := 9/10)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRLRL

theorem exclude_LLLLLLLRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R]) (q := 44/81)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLL

theorem exclude_LLLLLLLRRRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L]) (q := 10/11)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRRR

theorem exclude_LLLLLLRRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R]) (q := 11/18)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLL

theorem exclude_LLLLLLRRLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L]) (q := 8/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLRR

theorem exclude_LLLLLRRLLLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLL

theorem exclude_LLLLLRRLLRR : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L]) (q := 8/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLRR

theorem exclude_LLLLLRRLRRL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLRRL

theorem exclude_LLLLRRLLLLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLL

theorem exclude_LLLLRRLLLRR : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L]) (q := 8/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLRR

theorem exclude_LLLLRRLLRRL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLRRL

theorem exclude_LLLRRLLLLLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLL

theorem exclude_LLLRRLLLLRR : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLRR

theorem exclude_LLLRRLLLRRL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLRRL

theorem exclude_LLLLLLLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L]) (q := 11/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRR

theorem exclude_LLLLLLLLLRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L]) (q := 3/4)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRLR

theorem exclude_LLLLLLLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R]) (q := 4/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRRL

theorem exclude_LLLLLLLLRLRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R]) (q := 9/11)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRLRL

theorem exclude_LLLLLLLLRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R]) (q := 22/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRLL

theorem exclude_LLLLLLLLRRRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L]) (q := 5/6)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRRR

theorem exclude_LLLLLLLRLRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R]) (q := 9/10)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRLRLL

theorem exclude_LLLLLLLRRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R]) (q := 44/81)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLLL

theorem exclude_LLLLLLLRRLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLRR

theorem exclude_LLLLLLLRRRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R]) (q := 10/11)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRRRL

theorem exclude_LLLLLLRRLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R]) (q := 11/18)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLLL

theorem exclude_LLLLLLRRLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLRR

theorem exclude_LLLLLLRRLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R]) (q := 8/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLRRL

theorem exclude_LLLLLRRLLLLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLLL

theorem exclude_LLLLLRRLLLRR : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLRR

theorem exclude_LLLLLRRLLRRL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R]) (q := 8/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLRRL

theorem exclude_LLLLLRRLRRLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLRRLL

theorem exclude_LLLLRRLLLLLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLLL

theorem exclude_LLLLRRLLLLRR : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLRR

theorem exclude_LLLLRRLLLRRL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R]) (q := 8/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLRRL

theorem exclude_LLLLRRLLRRLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLRRLL

theorem exclude_LLLRRLLLLLLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLLL

theorem exclude_LLLRRLLLLLRR : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLRR

theorem exclude_LLLRRLLLLRRL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLRRL

theorem exclude_LLLRRLLLRRLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLRRLL

theorem exclude_LLLLLLLLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L]) (q := 44/117)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨11, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLRR

theorem exclude_LLLLLLLLLLRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L]) (q := 9/13)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRLR

theorem exclude_LLLLLLLLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R]) (q := 11/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRRL

theorem exclude_LLLLLLLLLRLRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R]) (q := 3/4)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRLRL

theorem exclude_LLLLLLLLLRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R]) (q := 4/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRRLL

theorem exclude_LLLLLLLLLRRRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L]) (q := 10/13)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRRRR

theorem exclude_LLLLLLLLRLRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R]) (q := 9/11)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRLRLL

theorem exclude_LLLLLLLLRRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R]) (q := 22/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRLLL

theorem exclude_LLLLLLLLRRLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L]) (q := 88/117)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRLRR

theorem exclude_LLLLLLLLRRRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R]) (q := 5/6)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRRRL

theorem exclude_LLLLLLLRLRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R]) (q := 9/10)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRLRLLL

theorem exclude_LLLLLLLRRLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R]) (q := 44/81)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLLLL

theorem exclude_LLLLLLLRRLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L]) (q := 88/117)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLLRR

theorem exclude_LLLLLLLRRLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLRRL

theorem exclude_LLLLLLLRRRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R]) (q := 10/11)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRRRLL

theorem exclude_LLLLLLRRLLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R]) (q := 11/18)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLLLL

theorem exclude_LLLLLLRRLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L]) (q := 88/117)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLLRR

theorem exclude_LLLLLLRRLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLRRL

theorem exclude_LLLLLLRRLRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R]) (q := 8/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLRRLL

theorem exclude_LLLLLRRLLLLLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLLLL

theorem exclude_LLLLLRRLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L]) (q := 88/117)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLLRR

theorem exclude_LLLLLRRLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLRRL

theorem exclude_LLLLLRRLLRRLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R]) (q := 8/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLRRLL

theorem exclude_LLLLLRRLRRLLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLRRLLL

theorem exclude_LLLLRRLLLLLLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLLLL

theorem exclude_LLLLRRLLLLLRR : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLLRR

theorem exclude_LLLLRRLLLLRRL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLRRL

theorem exclude_LLLLRRLLLRRLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R]) (q := 8/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLRRLL

theorem exclude_LLLLRRLLRRLLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLRRLLL

theorem exclude_LLLRRLLLLLLLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLLLL

theorem exclude_LLLRRLLLLLLRR : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLLRR

theorem exclude_LLLRRLLLLLRRL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLRRL

theorem exclude_LLLRRLLLLRRLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLRRLL

theorem exclude_LLLRRLLLRRLLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLRRLLL

theorem exclude_LLLLLLLLLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L]) (q := 22/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨12, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLLRR

theorem exclude_LLLLLLLLLLLRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L]) (q := 9/14)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨11, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLRLR

theorem exclude_LLLLLLLLLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R]) (q := 44/117)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨11, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLRRL

theorem exclude_LLLLLLLLLLRLLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.R,.L]) (q := 13/14)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRLLR

theorem exclude_LLLLLLLLLLRLRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R]) (q := 9/13)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRLRL

theorem exclude_LLLLLLLLLLRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R]) (q := 11/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRRLL

theorem exclude_LLLLLLLLLLRRRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L]) (q := 5/7)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRRRR

theorem exclude_LLLLLLLLLRLRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R]) (q := 3/4)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRLRLL

theorem exclude_LLLLLLLLLRRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R]) (q := 4/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRRLLL

theorem exclude_LLLLLLLLLRRLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRRLRR

theorem exclude_LLLLLLLLLRRRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R]) (q := 10/13)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRRRRL

theorem exclude_LLLLLLLLRLRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R]) (q := 9/11)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRLRLLL

theorem exclude_LLLLLLLLRRLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R]) (q := 22/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRLLLL

theorem exclude_LLLLLLLLRRLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRLLRR

theorem exclude_LLLLLLLLRRLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R]) (q := 88/117)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRLRRL

theorem exclude_LLLLLLLLRRRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R]) (q := 5/6)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRRRLL

theorem exclude_LLLLLLLRLRLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R,.R]) (q := 9/10)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRLRLLLL

theorem exclude_LLLLLLLRRLLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R]) (q := 44/81)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLLLLL

theorem exclude_LLLLLLLRRLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLLLRR

theorem exclude_LLLLLLLRRLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R]) (q := 88/117)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLLRRL

theorem exclude_LLLLLLLRRLRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLRRLL

theorem exclude_LLLLLLLRRRRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R,.R]) (q := 10/11)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRRRLLL

theorem exclude_LLLLLLRRLLLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R]) (q := 11/18)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLLLLL

theorem exclude_LLLLLLRRLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLLLRR

theorem exclude_LLLLLLRRLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R]) (q := 88/117)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLLRRL

theorem exclude_LLLLLLRRLLRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLRRLL

theorem exclude_LLLLLLRRLRRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R,.R]) (q := 8/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLRRLLL

theorem exclude_LLLLLRRLLLLLLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLLLLL

theorem exclude_LLLLLRRLLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLLLRR

theorem exclude_LLLLLRRLLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R]) (q := 88/117)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLLRRL

theorem exclude_LLLLLRRLLLRRLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLRRLL

theorem exclude_LLLLLRRLLRRLLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R,.R]) (q := 8/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLRRLLL

theorem exclude_LLLLLRRLRRLLLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLRRLLLL

theorem exclude_LLLLRRLLLLLLLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLLLLL

theorem exclude_LLLLRRLLLLLLRR : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.L,.L]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLLLRR

theorem exclude_LLLLRRLLLLLRRL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLLRRL

theorem exclude_LLLLRRLLLLRRLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLRRLL

theorem exclude_LLLLRRLLLRRLLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R,.R]) (q := 8/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLRRLLL

theorem exclude_LLLLRRLLRRLLLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLRRLLLL

theorem exclude_LLLRRLLLLLLLLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLLLLL

theorem exclude_LLLRRLLLLLLLRR : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLLLRR

theorem exclude_LLLRRLLLLLLRRL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLLRRL

theorem exclude_LLLRRLLLLLRRLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLRRLL

theorem exclude_LLLRRLLLLRRLLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLRRLLL

theorem exclude_LLLRRLLLRRLLLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLRRLLLL

theorem exclude_LLLLLLLLLLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L]) (q := 44/135)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨13, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLLLRR

theorem exclude_LLLLLLLLLLLLRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L]) (q := 3/5)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨12, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLLRLR

theorem exclude_LLLLLLLLLLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R]) (q := 22/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨12, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLLRRL

theorem exclude_LLLLLLLLLLLRLLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.R,.L]) (q := 13/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨11, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLRLLR

theorem exclude_LLLLLLLLLLLRLRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R]) (q := 9/14)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨11, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLRLRL

theorem exclude_LLLLLLLLLLLRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R]) (q := 44/117)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨11, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLRRLL

theorem exclude_LLLLLLLLLLLRRRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L]) (q := 2/3)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨11, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLRRRR

theorem exclude_LLLLLLLLLLRLLRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.L,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.R,.L,.R]) (q := 13/14)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRLLRL

theorem exclude_LLLLLLLLLLRLRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R]) (q := 9/13)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRLRLL

theorem exclude_LLLLLLLLLLRLRRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.L,.L]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRLRRR

theorem exclude_LLLLLLLLLLRRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R]) (q := 11/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRRLLL

theorem exclude_LLLLLLLLLLRRLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L]) (q := 88/135)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRRLRR

theorem exclude_LLLLLLLLLLRRRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.R,.L]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRRRLR

theorem exclude_LLLLLLLLLLRRRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R]) (q := 5/7)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRRRRL

theorem exclude_LLLLLLLLLRLRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R]) (q := 3/4)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRLRLLL

theorem exclude_LLLLLLLLLRLRLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.L,.L]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRLRLRR

theorem exclude_LLLLLLLLLRRLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R]) (q := 4/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRRLLLL

theorem exclude_LLLLLLLLLRRLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L]) (q := 88/135)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRRLLRR

theorem exclude_LLLLLLLLLRRLRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.R,.L]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRRLRLR

theorem exclude_LLLLLLLLLRRLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRRLRRL

theorem exclude_LLLLLLLLLRRRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R]) (q := 10/13)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRRRRLL

theorem exclude_LLLLLLLLRLRLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R,.R]) (q := 9/11)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRLRLLLL

theorem exclude_LLLLLLLLRLRLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.L,.L]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRLRLLRR

theorem exclude_LLLLLLLLRRLLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R]) (q := 22/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRLLLLL

theorem exclude_LLLLLLLLRRLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L]) (q := 88/135)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRLLLRR

theorem exclude_LLLLLLLLRRLLRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.R,.L]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRLLRLR

theorem exclude_LLLLLLLLRRLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRLLRRL

theorem exclude_LLLLLLLLRRLRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R]) (q := 88/117)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRLRRLL

theorem exclude_LLLLLLLLRRRRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R,.R]) (q := 5/6)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRRRLLL

theorem exclude_LLLLLLLRLRLLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R,.R,.R]) (q := 9/10)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRLRLLLLL

theorem exclude_LLLLLLLRLRLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R,.L,.L]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRLRLLLRR

theorem exclude_LLLLLLLRRLLLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R]) (q := 44/81)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLLLLLL

theorem exclude_LLLLLLLRRLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L]) (q := 88/135)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLLLLRR

theorem exclude_LLLLLLLRRLLLRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.R,.L]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLLLRLR

theorem exclude_LLLLLLLRRLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLLLRRL

theorem exclude_LLLLLLLRRLLRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R]) (q := 88/117)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLLRRLL

theorem exclude_LLLLLLLRRLRRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLRRLLL

theorem exclude_LLLLLLLRRLRRLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLRRLRR

theorem exclude_LLLLLLLRRRRLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R,.R,.R]) (q := 10/11)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRRRLLLL

theorem exclude_LLLLLLRRLLLLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R]) (q := 11/18)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLLLLLL

theorem exclude_LLLLLLRRLLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L]) (q := 88/135)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLLLLRR

theorem exclude_LLLLLLRRLLLLRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.R,.L]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLLLRLR

theorem exclude_LLLLLLRRLLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLLLRRL

theorem exclude_LLLLLLRRLLLRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R]) (q := 88/117)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLLRRLL

theorem exclude_LLLLLLRRLLRRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLRRLLL

theorem exclude_LLLLLLRRLLRRLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLRRLRR

theorem exclude_LLLLLLRRLRRLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R,.R,.R]) (q := 8/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLRRLLLL

theorem exclude_LLLLLLRRLRRLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLRRLLRR

theorem exclude_LLLLLRRLLLLLLLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.R]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLLLLLL

theorem exclude_LLLLLRRLLLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.L,.L]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLLLLRR

theorem exclude_LLLLLRRLLLLLRLR : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.R,.L]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLLLRLR

theorem exclude_LLLLLRRLLLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L,.R]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLLLRRL

theorem exclude_LLLLLRRLLLLRRLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R,.R]) (q := 88/117)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLLRRLL

theorem exclude_LLLLLRRLLLRRLLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLRRLLL

theorem exclude_LLLLLRRLLLRRLRR : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLRRLRR

theorem exclude_LLLLLRRLLRRLLLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R,.R,.R]) (q := 8/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLRRLLLL

theorem exclude_LLLLLRRLLRRLLRR : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLRRLLRR

theorem exclude_LLLLLRRLRRLLLLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLRRLLLLL

theorem exclude_LLLLLRRLRRLLLRR : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLRRLLLRR

theorem exclude_LLLLRRLLLLLLLLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLLLLLL

theorem exclude_LLLLRRLLLLLLLRR : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.L,.L]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLLLLRR

theorem exclude_LLLLRRLLLLLLRLR : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.L,.R,.L]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLLLRLR

theorem exclude_LLLLRRLLLLLLRRL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.L,.L,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLLLRRL

theorem exclude_LLLLRRLLLLLRRLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLLRRLL

theorem exclude_LLLLRRLLLLRRLLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLRRLLL

theorem exclude_LLLLRRLLLLRRLRR : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLRRLRR

theorem exclude_LLLLRRLLLRRLLLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R,.R,.R]) (q := 8/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLRRLLLL

theorem exclude_LLLLRRLLLRRLLRR : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLRRLLRR

theorem exclude_LLLLRRLLRRLLLLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLRRLLLLL

theorem exclude_LLLLRRLLRRLLLRR : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLRRLLLRR

theorem exclude_LLLRRLLLLLLLLLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLLLLLL

theorem exclude_LLLRRLLLLLLLLRR : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLLLLRR

theorem exclude_LLLRRLLLLLLLRRL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLLLRRL

theorem exclude_LLLRRLLLLLLRRLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLLRRLL

theorem exclude_LLLRRLLLLLRRLLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLRRLLL

theorem exclude_LLLRRLLLLLRRLRR : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLRRLRR

theorem exclude_LLLRRLLLLRRLLLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLRRLLLL

theorem exclude_LLLRRLLLLRRLLRR : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLRRLLRR

theorem exclude_LLLRRLLLRRLLLLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLRRLLLLL

theorem exclude_LLLRRLLLRRLLLRR : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLRRLLLRR

theorem exclude_LLLLLLLLLLLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L]) (q := 11/36)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨14, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLLLLRR

theorem exclude_LLLLLLLLLLLLLRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L]) (q := 9/16)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨13, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLLLRLR

theorem exclude_LLLLLLLLLLLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R]) (q := 44/135)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨13, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLLLRRL

theorem exclude_LLLLLLLLLLLLRLLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.R,.L]) (q := 13/16)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨12, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLLRLLR

theorem exclude_LLLLLLLLLLLLRLRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R]) (q := 3/5)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨12, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLLRLRL

theorem exclude_LLLLLLLLLLLLRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R]) (q := 22/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨12, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLLRRLL

theorem exclude_LLLLLLLLLLLLRRRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L]) (q := 5/8)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨12, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLLRRRR

theorem exclude_LLLLLLLLLLLRLLRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.L,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.R,.L,.R]) (q := 13/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨11, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLRLLRL

theorem exclude_LLLLLLLLLLLRLRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R]) (q := 9/14)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨11, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLRLRLL

theorem exclude_LLLLLLLLLLLRLRRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.L,.L]) (q := 7/8)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨11, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLRLRRR

theorem exclude_LLLLLLLLLLLRRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R]) (q := 44/117)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨11, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLRRLLL

theorem exclude_LLLLLLLLLLLRRLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L]) (q := 11/18)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨11, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLRRLRR

theorem exclude_LLLLLLLLLLLRRRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.R,.L]) (q := 7/8)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨11, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLRRRLR

theorem exclude_LLLLLLLLLLLRRRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R]) (q := 2/3)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨11, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLLRRRRL

theorem exclude_LLLLLLLLLLRLLRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.L,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.R,.L,.R,.R]) (q := 13/14)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRLLRLL

theorem exclude_LLLLLLLLLLRLRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R]) (q := 9/13)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRLRLLL

theorem exclude_LLLLLLLLLLRLRLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.L,.L]) (q := 7/8)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRLRLRR

theorem exclude_LLLLLLLLLLRLRRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.L,.L,.R]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRLRRRL

theorem exclude_LLLLLLLLLLRRLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R]) (q := 11/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRRLLLL

theorem exclude_LLLLLLLLLLRRLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L]) (q := 11/18)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRRLLRR

theorem exclude_LLLLLLLLLLRRLRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.R,.L]) (q := 7/8)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRRLRLR

theorem exclude_LLLLLLLLLLRRLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R]) (q := 88/135)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRRLRRL

theorem exclude_LLLLLLLLLLRRRLRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.L,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.R,.L,.R]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRRRLRL

theorem exclude_LLLLLLLLLLRRRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R]) (q := 5/7)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRRRRLL

theorem exclude_LLLLLLLLLLRRRRRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.L,.L]) (q := 15/16)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨10, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLLRRRRRR

theorem exclude_LLLLLLLLLRLRLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R,.R]) (q := 3/4)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRLRLLLL

theorem exclude_LLLLLLLLLRLRLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.L,.L]) (q := 7/8)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRLRLLRR

theorem exclude_LLLLLLLLLRLRLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.L,.L,.R]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRLRLRRL

theorem exclude_LLLLLLLLLRRLLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R]) (q := 4/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRRLLLLL

theorem exclude_LLLLLLLLLRRLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L]) (q := 11/18)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRRLLLRR

theorem exclude_LLLLLLLLLRRLLRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.R,.L]) (q := 7/8)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRRLLRLR

theorem exclude_LLLLLLLLLRRLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R]) (q := 88/135)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRRLLRRL

theorem exclude_LLLLLLLLLRRLRLRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.L,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.R,.L,.R]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRRLRLRL

theorem exclude_LLLLLLLLLRRLRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRRLRRLL

theorem exclude_LLLLLLLLLRRLRRRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.L,.L]) (q := 15/16)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRRLRRRR

theorem exclude_LLLLLLLLLRRRRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R,.R]) (q := 10/13)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRRRRLLL

theorem exclude_LLLLLLLLLRRRRLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.L,.L]) (q := 15/16)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨9, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLLRRRRLRR

theorem exclude_LLLLLLLLRLRLLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R,.R,.R]) (q := 9/11)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRLRLLLLL

theorem exclude_LLLLLLLLRLRLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R,.L,.L]) (q := 7/8)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRLRLLLRR

theorem exclude_LLLLLLLLRLRLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.L,.L,.R]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRLRLLRRL

theorem exclude_LLLLLLLLRRLLLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R]) (q := 22/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRLLLLLL

theorem exclude_LLLLLLLLRRLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L]) (q := 11/18)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRLLLLRR

theorem exclude_LLLLLLLLRRLLLRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.R,.L]) (q := 7/8)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRLLLRLR

theorem exclude_LLLLLLLLRRLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R]) (q := 88/135)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRLLLRRL

theorem exclude_LLLLLLLLRRLLRLRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.L,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.R,.L,.R]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRLLRLRL

theorem exclude_LLLLLLLLRRLLRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRLLRRLL

theorem exclude_LLLLLLLLRRLLRRRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.L,.L]) (q := 15/16)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRLLRRRR

theorem exclude_LLLLLLLLRRLRRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R,.R]) (q := 88/117)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRLRRLLL

theorem exclude_LLLLLLLLRRLRRLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.L,.L]) (q := 11/12)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRLRRLRR

theorem exclude_LLLLLLLLRRRRLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R,.R,.R]) (q := 5/6)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRRRLLLL

theorem exclude_LLLLLLLLRRRRLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R,.L,.L]) (q := 15/16)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨8, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLLRRRRLLRR

theorem exclude_LLLLLLLRLRLLLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R,.R,.R,.R]) (q := 9/10)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRLRLLLLLL

theorem exclude_LLLLLLLRLRLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R,.R,.L,.L]) (q := 9/10)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRLRLLLLRR

theorem exclude_LLLLLLLRLRLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R,.R,.R,.L,.L,.R]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRLRLLLRRL

theorem exclude_LLLLLLLRRLLLLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R]) (q := 44/81)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLLLLLLL

theorem exclude_LLLLLLLRRLLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L]) (q := 11/18)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLLLLLRR

theorem exclude_LLLLLLLRRLLLLRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.R,.L]) (q := 7/8)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLLLLRLR

theorem exclude_LLLLLLLRRLLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R]) (q := 88/135)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLLLLRRL

theorem exclude_LLLLLLLRRLLLRLRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.L,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.R,.L,.R]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLLLRLRL

theorem exclude_LLLLLLLRRLLLRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLLLRRLL

theorem exclude_LLLLLLLRRLLLRRRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.L,.L]) (q := 15/16)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLLLRRRR

theorem exclude_LLLLLLLRRLLRRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R,.R]) (q := 88/117)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLLRRLLL

theorem exclude_LLLLLLLRRLLRRLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.L,.L]) (q := 11/12)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLLRRLRR

theorem exclude_LLLLLLLRRLRRLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLRRLLLL

theorem exclude_LLLLLLLRRLRRLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R,.L,.L]) (q := 11/12)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLRRLLRR

theorem exclude_LLLLLLLRRLRRLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRLRRLRRL

theorem exclude_LLLLLLLRRRRLLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R,.R,.R,.R]) (q := 10/11)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRRRLLLLL

theorem exclude_LLLLLLLRRRRLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L,.R,.R,.R,.L,.L]) (q := 15/16)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨7, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLLRRRRLLLRR

theorem exclude_LLLLLLRRLLLLLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.R]) (q := 11/18)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLLLLLLL

theorem exclude_LLLLLLRRLLLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.L,.L]) (q := 11/18)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLLLLLRR

theorem exclude_LLLLLLRRLLLLLRLR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.R,.L]) (q := 7/8)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLLLLRLR

theorem exclude_LLLLLLRRLLLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L,.R]) (q := 88/135)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLLLLRRL

theorem exclude_LLLLLLRRLLLLRLRL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.L,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.R,.L,.R]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLLLRLRL

theorem exclude_LLLLLLRRLLLLRRLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R,.R]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLLLRRLL

theorem exclude_LLLLLLRRLLLLRRRR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.L,.L]) (q := 15/16)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLLLRRRR

theorem exclude_LLLLLLRRLLLRRLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R,.R]) (q := 88/117)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLLRRLLL

theorem exclude_LLLLLLRRLLLRRLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.L,.L]) (q := 11/12)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLLRRLRR

theorem exclude_LLLLLLRRLLRRLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLRRLLLL

theorem exclude_LLLLLLRRLLRRLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L]) (q := 11/12)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLRRLLRR

theorem exclude_LLLLLLRRLLRRLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLLRRLRRL

theorem exclude_LLLLLLRRLRRLLLLL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R,.R,.R,.R]) (q := 8/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLRRLLLLL

theorem exclude_LLLLLLRRLRRLLLRR : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R,.R,.L,.L]) (q := 11/12)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLRRLLLRR

theorem exclude_LLLLLLRRLRRLLRRL : Excluded (word [.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨6, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLLRRLRRLLRRL

theorem exclude_LLLLLRRLLLLLLLLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.R,.R]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLLLLLLL

theorem exclude_LLLLLRRLLLLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.L,.L]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLLLLLRR

theorem exclude_LLLLLRRLLLLLLRLR : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.L,.R,.L]) (q := 7/8)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLLLLRLR

theorem exclude_LLLLLRRLLLLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.L,.L,.R]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLLLLRRL

theorem exclude_LLLLLRRLLLLLRLRL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.L,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.R,.L,.R]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLLLRLRL

theorem exclude_LLLLLRRLLLLLRRLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L,.R,.R]) (q := 44/63)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLLLRRLL

theorem exclude_LLLLLRRLLLLLRRRR : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L,.L,.L]) (q := 15/16)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLLLRRRR

theorem exclude_LLLLLRRLLLLRRLLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R,.R,.R]) (q := 88/117)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLLRRLLL

theorem exclude_LLLLLRRLLLLRRLRR : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R,.L,.L]) (q := 11/12)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLLRRLRR

theorem exclude_LLLLLRRLLLRRLLLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLRRLLLL

theorem exclude_LLLLLRRLLLRRLLRR : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R,.L,.L]) (q := 11/12)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLRRLLRR

theorem exclude_LLLLLRRLLLRRLRRL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLLRRLRRL

theorem exclude_LLLLLRRLLRRLLLLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R,.R,.R,.R]) (q := 8/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLRRLLLLL

theorem exclude_LLLLLRRLLRRLLLRR : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R,.R,.L,.L]) (q := 11/12)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLRRLLLRR

theorem exclude_LLLLLRRLLRRLLRRL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLLRRLLRRL

theorem exclude_LLLLLRRLRRLLLLLL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R,.R,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLRRLLLLLL

theorem exclude_LLLLLRRLRRLLLLRR : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLRRLLLLRR

theorem exclude_LLLLLRRLRRLLLRRL : Excluded (word [.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R,.R,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨5, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLLRRLRRLLLRRL

theorem exclude_LLLLRRLLLLLLLLLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLLLLLLL

theorem exclude_LLLLRRLLLLLLLLRR : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLLLLLRR

theorem exclude_LLLLRRLLLLLLLRLR : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.R,.L,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.L,.R,.L]) (q := 7/8)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLLLLRLR

theorem exclude_LLLLRRLLLLLLLRRL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLLLLRRL

theorem exclude_LLLLRRLLLLLLRLRL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.R,.L,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.L,.R,.L,.R]) (q := 14/15)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLLLRLRL

theorem exclude_LLLLRRLLLLLLRRLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLLLRRLL

theorem exclude_LLLLRRLLLLLLRRRR : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.R,.R,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.L,.L,.L,.L]) (q := 15/16)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLLLRRRR

theorem exclude_LLLLRRLLLLLRRLLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLLRRLLL

theorem exclude_LLLLRRLLLLLRRLRR : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L]) (q := 11/12)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLLRRLRR

theorem exclude_LLLLRRLLLLRRLLLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R]) (q := 22/27)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLRRLLLL

theorem exclude_LLLLRRLLLLRRLLRR : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L]) (q := 11/12)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLRRLLRR

theorem exclude_LLLLRRLLLLRRLRRL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLLRRLRRL

theorem exclude_LLLLRRLLLRRLLLLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R]) (q := 8/9)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLRRLLLLL

theorem exclude_LLLLRRLLLRRLLLRR : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L]) (q := 11/12)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLRRLLLRR

theorem exclude_LLLLRRLLLRRLLRRL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLLRRLLRRL

theorem exclude_LLLLRRLLRRLLLLLL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLRRLLLLLL

theorem exclude_LLLLRRLLRRLLLLRR : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLRRLLLLRR

theorem exclude_LLLLRRLLRRLLLRRL : Excluded (word [.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨4, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLLRRLLRRLLLRRL

theorem exclude_LLLRRLLLLLLLLLLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLLLLLLL

theorem exclude_LLLRRLLLLLLLLLRR : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLLLLLRR

theorem exclude_LLLRRLLLLLLLLRRL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLLLLRRL

theorem exclude_LLLRRLLLLLLLRRLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLLLRRLL

theorem exclude_LLLRRLLLLLLRRLLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLLRRLLL

theorem exclude_LLLRRLLLLLLRRLRR : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLLRRLRR

theorem exclude_LLLRRLLLLLRRLLLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLRRLLLL

theorem exclude_LLLRRLLLLLRRLLRR : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLRRLLRR

theorem exclude_LLLRRLLLLLRRLRRL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.R,.R,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.L,.L,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLLRRLRRL

theorem exclude_LLLRRLLLLRRLLLLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLRRLLLLL

theorem exclude_LLLRRLLLLRRLLLRR : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLRRLLLRR

theorem exclude_LLLRRLLLLRRLLRRL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L,.R,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLLRRLLRRL

theorem exclude_LLLRRLLLRRLLLLLL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L,.L,.L,.L,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R,.R,.R,.R,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLRRLLLLLL

theorem exclude_LLLRRLLLRRLLLLRR : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L,.L,.L,.R,.R]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R,.R,.R,.L,.L]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLRRLLLLRR

theorem exclude_LLLRRLLLRRLLLRRL : Excluded (word [.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L,.L,.L,.R,.R,.L]) := by
  apply certify _ (word [.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R,.R,.R,.L,.L,.R]) (q := 44/45)
  · funext i; fin_cases i <;> rfl
  · exact ⟨⟨3, rfl⟩, ⟨0, rfl⟩⟩
  · decide +kernel
  · decide +kernel
  · decide +kernel
#print axioms AtlasBridge.exclude_LLLRRLLLRRLLLRRL
end AtlasBridge
