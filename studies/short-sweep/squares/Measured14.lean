import Counted
import Short14
/-!
# Exact distinct-site counts for LLLRLLLLLLLLLR

A count through physical time t includes the location of the head at t.
The last segment therefore runs one departure beyond the join.
-/
namespace StripMotion.Short14
open StripGeometry

set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

def afterMark : Packed := ⟨⟨(12,10),(0,1)⟩,0x303000003030000030300000303000003030000030300000000040704040707040407070404070704040707040407070300000101050808080808080808080808080808080808080907030000000004090808080808080808080808080808080809080400000000030708090808080808080808080808080808090804010403000003070808090808080808080808080808080908040105070300000004080808090808080808080808080809080401050804000000000408080808090808080808080808090804010508080400000003070808080808090808080808080908040105080808070300000307080808080808090c0c0c0c0c0b04010508080808070300000004080808080808080d1a1a16140802050808080808040000000004080808080808080d1f3b30170e06080808080808040000000307080808080808080e1a3730151109080808080808070300000307080808080808080f171918160e08090808080808070300000004080808080808090d0f0f0e100b04070808080808040000000004080808080809080809090808060407080808080804000000030708080808090808080808080808080809080808080703000003070808080908080808080808080808080809080808070300000004080809080808080808080808080808080809080804000000000408090808080808080808080808080808080809080400000003070908080808080808080808080808080808080809050100000307070707040407070404040407070404070704040705010000000303030300000303000000000303000003030000030300000000000000000000000000000000000000000000000000000000⟩

theorem count0 : Measured frame actual q0 q1 128 26 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count1 : Measured frame actual q1 q2 128 13 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count2 : Measured frame actual q2 q3 128 13 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count3 : Measured frame actual q3 q4 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count4 : Measured frame actual q4 q5 128 6 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count5 : Measured frame actual q5 q6 128 18 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count6 : Measured frame actual q6 q7 128 9 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count7 : Measured frame actual q7 q8 128 6 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count8 : Measured frame actual q8 q9 128 19 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count9 : Measured frame actual q9 q10 128 18 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count10 : Measured frame actual q10 q11 128 21 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count11 : Measured frame actual q11 q12 128 18 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count12 : Measured frame actual q12 q13 128 17 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count13 : Measured frame actual q13 q14 128 19 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count14 : Measured frame actual q14 q15 128 19 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count15 : Measured frame actual q15 q16 128 16 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count16 : Measured frame actual q16 q17 128 19 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count17 : Measured frame actual q17 q18 128 18 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count18 : Measured frame actual q18 q19 128 19 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count19 : Measured frame actual q19 q20 128 16 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count20 : Measured frame actual q20 q21 128 20 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count21 : Measured frame actual q21 q22 128 16 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count22 : Measured frame actual q22 q23 128 16 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count23 : Measured frame actual q23 q24 128 18 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count24 : Measured frame actual q24 q25 128 17 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count25 : Measured frame actual q25 s0 32 5 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem start_count : Measured frame actual q0 s0 3232 402 := by
  exact (Measured.join (Measured.join (Measured.join (Measured.join count0 (Measured.join count1 count2)) (Measured.join count3 (Measured.join count4 count5))) (Measured.join (Measured.join count6 (Measured.join count7 count8)) (Measured.join (Measured.join count9 count10) (Measured.join count11 count12)))) (Measured.join (Measured.join (Measured.join count13 (Measured.join count14 count15)) (Measured.join count16 (Measured.join count17 count18))) (Measured.join (Measured.join count19 (Measured.join count20 count21)) (Measured.join (Measured.join count22 count23) (Measured.join count24 count25)))))

theorem cost0 : Packed.bumpCount frame band.v 61 s0=7 := by decide +kernel
theorem cost1 : Packed.bumpCount frame band.v 32 s1=4 := by decide +kernel
theorem cost2 : Packed.bumpCount frame band.v 81 s2=11 := by decide +kernel
theorem cost3 : Packed.bumpCount frame band.v 32 s3=4 := by decide +kernel
theorem cost4 : Packed.bumpCount frame band.v 173 s4=23 := by decide +kernel
theorem cost5 : Packed.bumpCount frame band.v 32 s5=4 := by decide +kernel
theorem cost6 : Packed.bumpCount frame band.v 93 s6=13 := by decide +kernel
theorem cost7 : Packed.bumpCount frame band.v 32 s7=4 := by decide +kernel
theorem cost8 : Packed.bumpCount frame band.v 157 s8=23 := by decide +kernel
theorem cost9 : Packed.bumpCount frame band.v 32 s9=4 := by decide +kernel
theorem throughSeg : band.segment (.fixed ⟨true,true⟩) s10 afterMark 51=true := by decide +kernel
theorem throughCost : Packed.bumpCount frame band.v 51 s10=9 := by decide +kernel

theorem cost10 : Packed.bumpCount frame band.v 109 s10=15 := by decide +kernel
theorem cost11 : Packed.bumpCount frame band.v 32 s11=4 := by decide +kernel
theorem cost12 : Packed.bumpCount frame band.v 177 s12=23 := by decide +kernel
theorem cost13 : Packed.bumpCount frame band.v 32 s13=4 := by decide +kernel
theorem cost14 : Packed.bumpCount frame band.v 129 s14=17 := by decide +kernel
theorem cost15 : Packed.bumpCount frame band.v 32 s15=4 := by decide +kernel
theorem cost16 : Packed.bumpCount frame band.v 72 s16=12 := by decide +kernel

def earlyGain : Duration := fun a b => 7 + (a+1)*4 + 11 + (b+1)*4
theorem early_cost :
    Tallied layout band.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      SE (Packed.inflate frame s4) early earlyGain := by
  have result := (Tallied.join (Tallied.join (Tallied.join (band.tally fits seg0 cost0) (band.tally fits seg1 cost1)) (band.tally fits seg2 cost2)) (band.tally fits seg3 cost3))
  exact result

def lateGain : Duration := fun a b => 23 + (a+1)*4 + 13 + (b+1)*4 + 23 + (a+1)*4 + 15 + (b+1)*4 + 23 + (a+1)*4 + 17 + (b+1)*4 + 12
theorem late_cost :
    Tallied layout band.P (raw actual.cyclic) SE (Packed.inflate frame s4)
      NW (Packed.inflate frame s17) late lateGain := by
  have result := (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (band.tally fits seg4 cost4) (band.tally fits seg5 cost5)) (band.tally fits seg6 cost6)) (band.tally fits seg7 cost7)) (band.tally fits seg8 cost8)) (band.tally fits seg9 cost9)) (band.tally fits seg10 cost10)) (band.tally fits seg11 cost11)) (band.tally fits seg12 cost12)) (band.tally fits seg13 cost13)) (band.tally fits seg14 cost14)) (band.tally fits seg15 cost15)) (band.tally fits seg16 cost16))
  exact result

def partialRunGain : Duration := fun a b => 7 + (a+1)*4 + 11 + (b+1)*4 + 23 + (a+1)*4 + 13 + (b+1)*4 + 23 + (a+1)*4 + 9
theorem partialRun_cost :
    Tallied layout band.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      ⟨true,true⟩ (Packed.inflate frame afterMark) (fun a b => partialRun a b+1) partialRunGain := by
  have result := (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (band.tally fits seg0 cost0) (band.tally fits seg1 cost1)) (band.tally fits seg2 cost2)) (band.tally fits seg3 cost3)) (band.tally fits seg4 cost4)) (band.tally fits seg5 cost5)) (band.tally fits seg6 cost6)) (band.tally fits seg7 cost7)) (band.tally fits seg8 cost8)) (band.tally fits seg9 cost9)) (band.tally fits throughSeg throughCost))
  exact result

theorem gain_law (j : Nat) : earlyGain j j + lateGain j j=160+16+32*j := by
  unfold earlyGain lateGain
  omega

theorem partial_gain (j : Nat) : partialRunGain j j=106+20*j := by
  unfold partialRunGain
  omega

theorem prior (j : Nat) :
    fresh (raw actual.cyclic) blankWalk (3232+Certificate.ticks 1308 j) =
      402+160*j+16*j*j :=
  (witness fits).block_fresh arrived (by decide : 128≤1308) duration
    (Measured.from_blank start_count) (Tallied.join early_cost late_cost) gain_law j

theorem later_area (k : Nat) :
    Area actual (512319+Certificate.ticks 16316 k)=64772+2036*k+16*k*k := by
  have eq : 512319+Certificate.ticks 16316 k+1=
      3232+(Certificate.ticks 1308 (k+58)+(partialRun (k+58) (k+58)+1)) := by
    rw [partial_time]
    unfold Certificate.ticks
    grind
  unfold Area
  rw [eq,(witness fits).part_fresh arrived (by decide : 128≤1308) duration partialRun_cost,
      prior,partial_gain]
  grind

theorem physical_area (k : Nat) :
    HasSize (Territory actual (512319+Certificate.ticks 16316 k)) (64772+2036*k+16*k*k) := by
  rw [←later_area]
  exact area_cardinality _ _

end StripMotion.Short14
#print axioms StripMotion.Short14.later_area
#print axioms StripMotion.Short14.physical_area
