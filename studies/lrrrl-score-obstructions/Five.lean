import FaceA
import FaceB
import FaceC
import FaceD
import FaceE
import Links
namespace Five
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

-- Subtract the fixed adjustment at each face to recover the original signed score.
def signed (f : Face) (h : List Event) (offset : Nat) : Int :=
  (score f h : Int) - offset

theorem supply {a b c d e : List Event} (ha : History fa fa.root a) (hb : History fb fb.root b) (hc : History fc fc.root c) (hd : History fd fd.root d) (he : History fe fe.root e) :
    signed fa a 200 + signed fb b 970 + signed fc c 753 + signed fd d 1064 + signed fe e 1081 ≤ 1086 := by
  have sa := uppera ha
  have sb := upperb hb
  have sc := upperc hc
  have sd := upperd hd
  have se := uppere he
  unfold signed
  omega

theorem demand {a b c d e : List Event} (ha : History fa fa.root a) (hb : History fb fb.root b) (hc : History fc fc.root c) (hd : History fd fd.root d) (he : History fe fe.root e)
    (m0 : Match (trace 1 b) (trace 3 c))
    (m1 : Match (trace 3 b) (trace 1 c))
    (m2 : Match (trace 1 d) (trace 3 e))
    (m3 : Match (trace 3 d) (trace 1 e))
    (m4 : Match (trace 2 a) (trace 0 b))
    (m5 : Match (trace 2 b) (trace 0 e))
    (m6 : Match (trace 2 c) (trace 0 d)) :
    signed fa a 200 + signed fb b 970 + signed fc c 753 + signed fd d 1064 + signed fe e 1081 = 1087 := by
  have nb1 : Numbered 0 (trace 1 b) 16 := numbered okb hb 247186 (by decide) (by decide +kernel) 1 (by decide)
  have nc3 : Numbered 0 (trace 3 c) 16 := numbered okc hc 65964 (by decide) (by decide +kernel) 3 (by decide)
  have z0 := pair0 nb1 nc3 m0
  have nb3 : Numbered 0 (trace 3 b) 16 := numbered okb hb 247186 (by decide) (by decide +kernel) 3 (by decide)
  have nc1 : Numbered 0 (trace 1 c) 16 := numbered okc hc 65964 (by decide) (by decide +kernel) 1 (by decide)
  have z1 := pair1 nb3 nc1 m1
  have nd1 : Numbered 0 (trace 1 d) 16 := numbered okd hd 49547 (by decide) (by decide +kernel) 1 (by decide)
  have ne3 : Numbered 0 (trace 3 e) 16 := numbered oke he 160912 (by decide) (by decide +kernel) 3 (by decide)
  have z2 := pair2 nd1 ne3 m2
  have nd3 : Numbered 0 (trace 3 d) 16 := numbered okd hd 49547 (by decide) (by decide +kernel) 3 (by decide)
  have ne1 : Numbered 0 (trace 1 e) 16 := numbered oke he 160912 (by decide) (by decide +kernel) 1 (by decide)
  have z3 := pair3 nd3 ne1 m3
  have na2 : Numbered 0 (trace 2 a) 16 := numbered oka ha 1849 (by decide) (by decide +kernel) 2 (by decide)
  have nb0 : Numbered 0 (trace 0 b) 16 := numbered okb hb 247186 (by decide) (by decide +kernel) 0 (by decide)
  have z4 := pair4 na2 nb0 m4
  have nb2 : Numbered 0 (trace 2 b) 16 := numbered okb hb 247186 (by decide) (by decide +kernel) 2 (by decide)
  have ne0 : Numbered 0 (trace 0 e) 16 := numbered oke he 160912 (by decide) (by decide +kernel) 0 (by decide)
  have z5 := pair5 nb2 ne0 m5
  have nc2 : Numbered 0 (trace 2 c) 16 := numbered okc hc 65964 (by decide) (by decide +kernel) 2 (by decide)
  have nd0 : Numbered 0 (trace 0 d) 16 := numbered okd hd 49547 (by decide) (by decide +kernel) 0 (by decide)
  have z6 := pair6 nc2 nd0 m6
  unfold signed
  rw [splitScore ha, splitScore hb, splitScore hc, splitScore hd, splitScore he]
  change (((1 * points [] (trace 0 a) + 1 * points [] (trace 1 a) + 1 * points w4 (trace 2 a) + 1 * points [] (trace 3 a) : Nat) : Int) - 200) +
    (((1 * points w4 (trace 0 b) + 1 * points w0 (trace 1 b) + 1 * points w5 (trace 2 b) + 1 * points w1 (trace 3 b) : Nat) : Int) - 970) +
    (((1 * points [] (trace 0 c) + 1 * points w1 (trace 1 c) + 1 * points w6 (trace 2 c) + 1 * points w0 (trace 3 c) : Nat) : Int) - 753) +
    (((1 * points w6 (trace 0 d) + 1 * points w2 (trace 1 d) + 1 * points [] (trace 2 d) + 1 * points w3 (trace 3 d) : Nat) : Int) - 1064) +
    (((1 * points w5 (trace 0 e) + 1 * points w3 (trace 1 e) + 1 * points [] (trace 2 e) + 1 * points w2 (trace 3 e) : Nat) : Int) - 1081) = 1087
  simp only [Nat.one_mul,blank]
  omega

theorem impossible {a b c d e : List Event} (ha : History fa fa.root a) (hb : History fb fb.root b) (hc : History fc fc.root c) (hd : History fd fd.root d) (he : History fe fe.root e)
    (m0 : Match (trace 1 b) (trace 3 c))
    (m1 : Match (trace 3 b) (trace 1 c))
    (m2 : Match (trace 1 d) (trace 3 e))
    (m3 : Match (trace 3 d) (trace 1 e))
    (m4 : Match (trace 2 a) (trace 0 b))
    (m5 : Match (trace 2 b) (trace 0 e))
    (m6 : Match (trace 2 c) (trace 0 d)) : False := by
  have cap := supply ha hb hc hd he
  have req := demand ha hb hc hd he m0 m1 m2 m3 m4 m5 m6
  omega

#print axioms supply
#print axioms demand
#print axioms impossible
end Five
