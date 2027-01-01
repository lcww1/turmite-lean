import FaceA
import FaceB
namespace Pair

theorem conflict {a b} (A : History fa fa.root a) (B : History fb fb.root b)
    (r : early fa a + early fb b = 3)
    (x : fifth fa a + fifth fb b = 1)
    (y : sixth fa a + sixth fb b = 1) : False := by
  have u := possiblea A
  have v := possibleb B
  simp only [List.mem_cons,List.not_mem_nil,or_false,score] at u v
  omega

#print axioms conflict
end Pair
