import Links
import Witness
import SmallWords
import FaceF
import FaceG
import FaceH
namespace Five
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

def sidesMatch (u v : Bits) :=
  hit u 5 + hit v 5 = 1 ∧ hit u 10 + hit v 10 = 1

def centerMatch (u v : Bits) :=
  sidesMatch u v ∧ hit u 1 + hit u 2 + hit u 3 + hit v 1 + hit v 2 + hit v 3 = 3

theorem sideDemand {u v : Bits} (hu : Numbered 0 u 16) (hv : Numbered 0 v 16)
    (m : sidesMatch u v) : points side u + points side v = 2 := by
  rw [expand hu, expand hv]
  simp [side,List.getD]
  have a := total u 5
  have b := total v 5
  have c := total u 10
  have d := total v 10
  unfold sidesMatch at m
  omega

theorem centerDemand {u v : Bits} (hu : Numbered 0 u 16) (hv : Numbered 0 v 16)
    (m : centerMatch u v) : points central u + points central v = 5 := by
  rw [expand hu, expand hv]
  simp [central,List.getD]
  have a := total u 5
  have b := total v 5
  have c := total u 10
  have d := total v 10
  unfold centerMatch sidesMatch at m
  omega

theorem eightOfNine {a b c : List Event}
    (ha : History ff ff.root a) (hb : History fg fg.root b) (hc : History fh fh.root c)
    (ab : centerMatch (trace 2 a) (trace 0 b))
    (bc : sidesMatch (trace 1 b) (trace 3 c))
    (cb : sidesMatch (trace 3 b) (trace 1 c)) : False := by
  have x := upperf ha
  have y := upperg hb
  have z := upperh hc
  have na2 : Numbered 0 (trace 2 a) 16 := numbered okf ha 1973 (by decide) (by decide +kernel) 2 (by decide)
  have nb0 : Numbered 0 (trace 0 b) 16 := numbered okg hb 49221 (by decide) (by decide +kernel) 0 (by decide)
  have nb1 : Numbered 0 (trace 1 b) 16 := numbered okg hb 49221 (by decide) (by decide +kernel) 1 (by decide)
  have nb3 : Numbered 0 (trace 3 b) 16 := numbered okg hb 49221 (by decide) (by decide +kernel) 3 (by decide)
  have nc1 : Numbered 0 (trace 1 c) 16 := numbered okh hc 65602 (by decide) (by decide +kernel) 1 (by decide)
  have nc3 : Numbered 0 (trace 3 c) 16 := numbered okh hc 65602 (by decide) (by decide +kernel) 3 (by decide)
  have d := centerDemand na2 nb0 ab
  have e := sideDemand nb1 nc3 bc
  have f := sideDemand nb3 nc1 cb
  have req : score ff a + score fg b + score fh c = 9 := by
    rw [splitScore ha,splitScore hb,splitScore hc]
    change (1 * points [] (trace 0 a) + 1 * points [] (trace 1 a) +
      1 * points central (trace 2 a) + 1 * points [] (trace 3 a)) +
      (1 * points central (trace 0 b) + 1 * points side (trace 1 b) +
      1 * points [] (trace 2 b) + 1 * points side (trace 3 b)) +
      (1 * points [] (trace 0 c) + 1 * points side (trace 1 c) +
      1 * points [] (trace 2 c) + 1 * points side (trace 3 c)) = 9
    simp only [Nat.one_mul,blank]
    omega
  omega

theorem attainf : ∃ h, History ff ff.root h ∧ score ff h = 0 :=
  ⟨replay ff.root wordf, sound (by decide +kernel), by decide +kernel⟩
theorem attaing : ∃ h, History fg fg.root h ∧ score fg h = 5 :=
  ⟨replay fg.root wordg, sound (by decide +kernel), by decide +kernel⟩
theorem attainh : ∃ h, History fh fh.root h ∧ score fh h = 3 :=
  ⟨replay fh.root wordh, sound (by decide +kernel), by decide +kernel⟩

#print axioms eightOfNine
#print axioms attainf
#print axioms attaing
#print axioms attainh
end Five
