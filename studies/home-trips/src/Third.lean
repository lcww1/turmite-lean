import ThirdFirst
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.Third
open Fast

theorem paid1452 : 24 ≤ (trips 3 2 1452).card := by
  apply payStart (a:=1452) (u:=24) (d:=2) [263,367,437,488,532,647,727,774,788,842,856,907,931,997,1040,1126,1148,1195,1243,1284,1326,1368,1408,1428]
  decide +kernel
theorem covered2756 : 1 * Fast.owners (2+0) 2756 ≤ 24 := by
  decide +kernel

theorem paid2757 : 53 ≤ (trips 3 2 2757).card := by
  apply payStart (a:=2757) (u:=53) (d:=2) [263,367,437,488,532,647,727,774,788,842,856,907,931,997,1040,1126,1148,1195,1243,1284,1326,1368,1408,1428,1448,1481,1606,1697,1717,1746,1777,1790,1907,1932,1973,2000,2084,2097,2145,2174,2222,2259,2276,2294,2337,2396,2435,2466,2549,2595,2603,2652,2706]
  decide +kernel
theorem covered3535 : 1 * Fast.owners (2+0) 3535 ≤ 53 := by
  decide +kernel

theorem paid3536 : 60 ≤ (trips 3 2 3536).card := by
  apply payStart (a:=3536) (u:=60) (d:=2) [263,367,437,488,532,647,727,774,788,842,856,907,931,997,1040,1126,1148,1195,1243,1284,1326,1368,1408,1428,1448,1481,1606,1697,1717,1746,1777,1790,1907,1932,1973,2000,2084,2097,2145,2174,2222,2259,2276,2294,2337,2396,2435,2466,2549,2595,2603,2652,2706,2751,2796,2826,2886,3028,3070,3135,3192,3209,3267,3371,3476,3513]
  decide +kernel

theorem always (t : ℕ) : PaidBand 0 1 3 2 t (fun _ => 0) := by
  by_cases h5 : 3536 ≤ t
  · exact payLast (p:=0) (q:=1) (d:=2) (u:=60) (a:=3536) h5 paid3536 (by decide)
  by_cases h4 : 2757 ≤ t
  · exact paySpan (p:=0) (q:=1) (d:=2) (u:=53) (a:=2757) (b:=3535) h4 (by omega) paid2757 covered3535
  by_cases h3 : 1452 ≤ t
  · exact paySpan (p:=0) (q:=1) (d:=2) (u:=24) (a:=1452) (b:=2756) h3 (by omega) paid1452 covered2756
  by_cases h2 : 857 ≤ t
  · exact paySpan (p:=0) (q:=1) (d:=2) (u:=10) (a:=857) (b:=1451) h2 (by omega) paid857 covered1451
  by_cases h1 : 533 ≤ t
  · exact paySpan (p:=0) (q:=1) (d:=2) (u:=4) (a:=533) (b:=856) h1 (by omega) paid533 covered856
  exact paySpan (p:=0) (q:=1) (d:=2) (u:=0) (a:=0) (b:=532) (Nat.zero_le _) (by omega) paid0 covered532
end TurmiteLean.Highways.PhaseOne.Returns.Home.Third
