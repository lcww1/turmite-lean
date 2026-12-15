import Counted
import Short15
/-!
# Exact distinct-site counts for LLLRLLLLLLLLLLR

A count through physical time t includes the location of the head at t.
The last segment therefore runs one departure beyond the join.
-/
namespace StripMotion.Short15
open StripGeometry

set_option maxRecDepth 32768
set_option maxHeartbeats 24000000

def afterMark : Packed := ⟨⟨(-13,16),(-1,0)⟩,0x1000000000003030000030300000303000003030000030300000303000003030203040300000307070404070704040707040407070404070704040707040407070607070300000307090808080808080808080808080808080808080808080808080908040000000004080908080808080808080808080808080808080808080808090808040000000004080809080808080808080808080808080808080808080809080808070300000307080808090808080808080808080808080808080808080908080808070300000307080808080908080808080808080808080808080907070808080808040000000105080808080809080808080808080808080808090804040808080808040000000105080808080808090808080808080808080808091713060808080808070300000307080808080808080908080c0c0c0c0c0c0c0c1d2b1a0b0808080808070300000307080808080808080809080c181818181818182926130b080808080804000000000408080808080808080c0d0c182828282826262623160c080808080804000000000408080808080808080c18191a2832343531333124190c080808080804000000030708080808080808080c182728465448474341352a180b080808080804000000030708080808080808090d1d2c335590877a6d3a322b170b0808080808070300000004080808080808080714243441639cf2e170412c23170b0808080808070300000004080808080808080b182638567997e1d87251381d130b0808080808040000000307080808080808080d152538527b90817f71524126140c0808080808040000000307080808080808080c1626374f736b5c5c5346352b190c0808080808070300000004080808080808080c16242c404041413c392c3127170c0808080808070300000004080808080808080c1413191919282f2c24222928180c0808080808050100000307080808080808080c0d0a0a0c182321221c181819180c080808080805010000030708080808080808090808080c1a1914110c0c0c0c0d0c080808080807030000000408080808080809080808080c0c0d08030808080808090808080808070300000004080808080809080808080808080805010408080808080908080808040000000307080808080908080808080808080808050104080808080809080808040000000307080808090808080808080808080808080501040808080808090808060200000004080809080808080808080808080808080805010408080808080908060200000004080908080808080808080808080808080808050104080808080809040000000307090808080808080808080808080808080808080501040707040407040000000304040404070704040707040407070404070704040704000303000003030000000000000000030300000303000003030000030300000303000000000000000000000000000000000000000000000000000000000000000000000000000000000000⟩

theorem count0 : Measured frame actual q0 q1 128 26 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count1 : Measured frame actual q1 q2 128 12 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count2 : Measured frame actual q2 q3 128 14 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count3 : Measured frame actual q3 q4 128 3 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count4 : Measured frame actual q4 q5 128 3 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count5 : Measured frame actual q5 q6 128 9 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count6 : Measured frame actual q6 q7 128 15 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count7 : Measured frame actual q7 q8 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count8 : Measured frame actual q8 q9 128 4 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count9 : Measured frame actual q9 q10 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count10 : Measured frame actual q10 q11 128 7 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count11 : Measured frame actual q11 q12 128 11 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count12 : Measured frame actual q12 q13 128 16 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count13 : Measured frame actual q13 q14 128 4 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count14 : Measured frame actual q14 q15 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count15 : Measured frame actual q15 q16 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count16 : Measured frame actual q16 q17 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count17 : Measured frame actual q17 q18 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count18 : Measured frame actual q18 q19 128 18 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count19 : Measured frame actual q19 q20 128 18 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count20 : Measured frame actual q20 q21 128 10 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count21 : Measured frame actual q21 q22 128 2 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count22 : Measured frame actual q22 q23 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count23 : Measured frame actual q23 q24 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count24 : Measured frame actual q24 q25 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count25 : Measured frame actual q25 q26 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count26 : Measured frame actual q26 q27 128 15 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count27 : Measured frame actual q27 q28 128 18 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count28 : Measured frame actual q28 q29 128 19 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count29 : Measured frame actual q29 q30 128 4 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count30 : Measured frame actual q30 q31 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count31 : Measured frame actual q31 q32 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count32 : Measured frame actual q32 q33 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count33 : Measured frame actual q33 q34 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count34 : Measured frame actual q34 q35 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count35 : Measured frame actual q35 q36 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count36 : Measured frame actual q36 q37 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count37 : Measured frame actual q37 q38 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count38 : Measured frame actual q38 q39 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count39 : Measured frame actual q39 q40 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count40 : Measured frame actual q40 q41 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count41 : Measured frame actual q41 q42 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count42 : Measured frame actual q42 q43 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count43 : Measured frame actual q43 q44 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count44 : Measured frame actual q44 q45 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count45 : Measured frame actual q45 q46 128 4 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count46 : Measured frame actual q46 q47 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count47 : Measured frame actual q47 q48 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count48 : Measured frame actual q48 q49 128 2 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count49 : Measured frame actual q49 q50 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count50 : Measured frame actual q50 q51 128 7 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count51 : Measured frame actual q51 q52 128 15 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count52 : Measured frame actual q52 q53 128 15 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count53 : Measured frame actual q53 q54 128 17 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count54 : Measured frame actual q54 q55 128 4 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count55 : Measured frame actual q55 q56 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count56 : Measured frame actual q56 q57 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count57 : Measured frame actual q57 q58 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count58 : Measured frame actual q58 q59 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count59 : Measured frame actual q59 q60 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count60 : Measured frame actual q60 q61 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count61 : Measured frame actual q61 q62 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count62 : Measured frame actual q62 q63 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count63 : Measured frame actual q63 q64 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count64 : Measured frame actual q64 q65 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count65 : Measured frame actual q65 q66 128 19 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count66 : Measured frame actual q66 q67 128 17 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count67 : Measured frame actual q67 q68 128 7 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count68 : Measured frame actual q68 q69 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count69 : Measured frame actual q69 q70 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count70 : Measured frame actual q70 q71 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count71 : Measured frame actual q71 q72 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count72 : Measured frame actual q72 q73 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count73 : Measured frame actual q73 q74 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count74 : Measured frame actual q74 q75 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count75 : Measured frame actual q75 q76 128 0 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count76 : Measured frame actual q76 q77 128 15 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count77 : Measured frame actual q77 q78 128 16 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count78 : Measured frame actual q78 q79 128 19 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count79 : Measured frame actual q79 q80 128 18 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count80 : Measured frame actual q80 q81 128 19 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count81 : Measured frame actual q81 q82 128 15 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count82 : Measured frame actual q82 q83 128 18 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count83 : Measured frame actual q83 q84 128 18 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count84 : Measured frame actual q84 q85 128 17 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count85 : Measured frame actual q85 q86 128 17 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count86 : Measured frame actual q86 q87 128 16 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count87 : Measured frame actual q87 q88 128 16 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count88 : Measured frame actual q88 q89 128 18 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count89 : Measured frame actual q89 q90 128 20 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count90 : Measured frame actual q90 q91 128 16 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count91 : Measured frame actual q91 q92 128 17 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count92 : Measured frame actual q92 q93 128 18 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count93 : Measured frame actual q93 q94 128 15 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count94 : Measured frame actual q94 q95 128 18 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count95 : Measured frame actual q95 q96 128 18 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count96 : Measured frame actual q96 q97 128 16 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count97 : Measured frame actual q97 q98 128 18 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count98 : Measured frame actual q98 q99 128 16 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count99 : Measured frame actual q99 q100 128 14 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count100 : Measured frame actual q100 q101 128 19 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count101 : Measured frame actual q101 q102 128 17 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count102 : Measured frame actual q102 q103 128 18 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem count103 : Measured frame actual q103 s0 118 15 := by
  exact Measured.checked (by decide +kernel) (by decide +kernel)

theorem start_count : Measured frame actual q0 s0 13302 812 := by
  exact (Measured.join (Measured.join (Measured.join (Measured.join (Measured.join (Measured.join count0 (Measured.join count1 count2)) (Measured.join count3 (Measured.join count4 count5))) (Measured.join (Measured.join count6 (Measured.join count7 count8)) (Measured.join (Measured.join count9 count10) (Measured.join count11 count12)))) (Measured.join (Measured.join (Measured.join count13 (Measured.join count14 count15)) (Measured.join count16 (Measured.join count17 count18))) (Measured.join (Measured.join count19 (Measured.join count20 count21)) (Measured.join (Measured.join count22 count23) (Measured.join count24 count25))))) (Measured.join (Measured.join (Measured.join (Measured.join count26 (Measured.join count27 count28)) (Measured.join count29 (Measured.join count30 count31))) (Measured.join (Measured.join count32 (Measured.join count33 count34)) (Measured.join (Measured.join count35 count36) (Measured.join count37 count38)))) (Measured.join (Measured.join (Measured.join count39 (Measured.join count40 count41)) (Measured.join count42 (Measured.join count43 count44))) (Measured.join (Measured.join count45 (Measured.join count46 count47)) (Measured.join (Measured.join count48 count49) (Measured.join count50 count51)))))) (Measured.join (Measured.join (Measured.join (Measured.join (Measured.join count52 (Measured.join count53 count54)) (Measured.join count55 (Measured.join count56 count57))) (Measured.join (Measured.join count58 (Measured.join count59 count60)) (Measured.join (Measured.join count61 count62) (Measured.join count63 count64)))) (Measured.join (Measured.join (Measured.join count65 (Measured.join count66 count67)) (Measured.join count68 (Measured.join count69 count70))) (Measured.join (Measured.join count71 (Measured.join count72 count73)) (Measured.join (Measured.join count74 count75) (Measured.join count76 count77))))) (Measured.join (Measured.join (Measured.join (Measured.join count78 (Measured.join count79 count80)) (Measured.join count81 (Measured.join count82 count83))) (Measured.join (Measured.join count84 (Measured.join count85 count86)) (Measured.join (Measured.join count87 count88) (Measured.join count89 count90)))) (Measured.join (Measured.join (Measured.join count91 (Measured.join count92 count93)) (Measured.join count94 (Measured.join count95 count96))) (Measured.join (Measured.join count97 (Measured.join count98 count99)) (Measured.join (Measured.join count100 count101) (Measured.join count102 count103)))))))

theorem cost0 : Packed.bumpCount frame band.v 81 s0=10 := by decide +kernel
theorem cost1 : Packed.bumpCount frame band.v 32 s1=4 := by decide +kernel
theorem cost2 : Packed.bumpCount frame band.v 213 s2=29 := by decide +kernel
theorem cost3 : Packed.bumpCount frame band.v 32 s3=4 := by decide +kernel
theorem cost4 : Packed.bumpCount frame band.v 181 s4=23 := by decide +kernel
theorem cost5 : Packed.bumpCount frame band.v 32 s5=4 := by decide +kernel
theorem cost6 : Packed.bumpCount frame band.v 231 s6=31 := by decide +kernel
theorem cost7 : Packed.bumpCount frame band.v 32 s7=4 := by decide +kernel
theorem throughSeg : band.segment (.fixed NW) s8 afterMark 49=true := by decide +kernel
theorem throughCost : Packed.bumpCount frame band.v 49 s8=8 := by decide +kernel

theorem cost8 : Packed.bumpCount frame band.v 123 s8=17 := by decide +kernel
theorem cost9 : Packed.bumpCount frame band.v 32 s9=4 := by decide +kernel
theorem cost10 : Packed.bumpCount frame band.v 201 s10=25 := by decide +kernel
theorem cost11 : Packed.bumpCount frame band.v 32 s11=4 := by decide +kernel
theorem cost12 : Packed.bumpCount frame band.v 233 s12=31 := by decide +kernel
theorem cost13 : Packed.bumpCount frame band.v 32 s13=4 := by decide +kernel
theorem cost14 : Packed.bumpCount frame band.v 283 s14=39 := by decide +kernel
theorem cost15 : Packed.bumpCount frame band.v 32 s15=4 := by decide +kernel
theorem cost16 : Packed.bumpCount frame band.v 50 s16=7 := by decide +kernel

def earlyGain : Duration := fun a b => 10 + (a+1)*4 + 29 + (b+1)*4
theorem early_cost :
    Tallied layout band.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      SE (Packed.inflate frame s4) early earlyGain := by
  have result := (Tallied.join (Tallied.join (Tallied.join (band.tally fits seg0 cost0) (band.tally fits seg1 cost1)) (band.tally fits seg2 cost2)) (band.tally fits seg3 cost3))
  exact result

def lateGain : Duration := fun a b => 23 + (a+1)*4 + 31 + (b+1)*4 + 17 + (a+1)*4 + 25 + (b+1)*4 + 31 + (a+1)*4 + 39 + (b+1)*4 + 7
theorem late_cost :
    Tallied layout band.P (raw actual.cyclic) SE (Packed.inflate frame s4)
      NW (Packed.inflate frame s17) late lateGain := by
  have result := (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (band.tally fits seg4 cost4) (band.tally fits seg5 cost5)) (band.tally fits seg6 cost6)) (band.tally fits seg7 cost7)) (band.tally fits seg8 cost8)) (band.tally fits seg9 cost9)) (band.tally fits seg10 cost10)) (band.tally fits seg11 cost11)) (band.tally fits seg12 cost12)) (band.tally fits seg13 cost13)) (band.tally fits seg14 cost14)) (band.tally fits seg15 cost15)) (band.tally fits seg16 cost16))
  exact result

def partialRunGain : Duration := fun a b => 10 + (a+1)*4 + 29 + (b+1)*4 + 23 + (a+1)*4 + 31 + (b+1)*4 + 8
theorem partialRun_cost :
    Tallied layout band.P (raw actual.cyclic) NW (Packed.inflate frame s0)
      NW (Packed.inflate frame afterMark) (fun a b => partialRun a b+1) partialRunGain := by
  have result := (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (Tallied.join (band.tally fits seg0 cost0) (band.tally fits seg1 cost1)) (band.tally fits seg2 cost2)) (band.tally fits seg3 cost3)) (band.tally fits seg4 cost4)) (band.tally fits seg5 cost5)) (band.tally fits seg6 cost6)) (band.tally fits seg7 cost7)) (band.tally fits throughSeg throughCost))
  exact result

theorem gain_law (j : Nat) : earlyGain j j + lateGain j j=228+16+32*j := by
  unfold earlyGain lateGain
  omega

theorem partial_gain (j : Nat) : partialRunGain j j=117+16*j := by
  unfold partialRunGain
  omega

theorem prior (j : Nat) :
    fresh (raw actual.cyclic) blankWalk (13302+Certificate.ticks 1852 j) =
      812+228*j+16*j*j :=
  (witness fits).block_fresh arrived (by decide : 128≤1852) duration
    (Measured.from_blank start_count) (Tallied.join early_cost late_cost) gain_law j

theorem later_area (k : Nat) :
    Area actual (519304+Certificate.ticks 16316 k)=64769+2036*k+16*k*k := by
  have eq : 519304+Certificate.ticks 16316 k+1=
      13302+(Certificate.ticks 1852 (k+56)+(partialRun (k+56) (k+56)+1)) := by
    rw [partial_time]
    unfold Certificate.ticks
    grind
  unfold Area
  rw [eq,(witness fits).part_fresh arrived (by decide : 128≤1852) duration partialRun_cost,
      prior,partial_gain]
  grind

theorem physical_area (k : Nat) :
    HasSize (Territory actual (519304+Certificate.ticks 16316 k)) (64769+2036*k+16*k*k) := by
  rw [←later_area]
  exact area_cardinality _ _

end StripMotion.Short15
#print axioms StripMotion.Short15.later_area
#print axioms StripMotion.Short15.physical_area
