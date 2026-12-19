import Mirrors
import CheckLRL
import CheckLRR
import CheckLRLL
import CheckLRRR
import CheckLLLRR
import CheckLLRRL
import CheckLLRRR
import CheckLRRLL
import CheckLRRRL

namespace TurmiteLean.Highways.Short
open Memory

def fivePhases : List Word := [
  ⟨[.left,.left,.left,.right,.right],by decide⟩,
  ⟨[.left,.left,.right,.right,.left],by decide⟩,
  ⟨[.left,.left,.right,.right,.right],by decide⟩,
  ⟨[.left,.right,.right,.left,.left],by decide⟩,
  ⟨[.left,.right,.right,.right,.left],by decide⟩]

/-- The initial segment is computed in the kernel. The longer C++ experiments
supply no hypotheses to this theorem. -/
theorem lower_bound (w : Word) (member : w ∈ [LRL,LRR,LRLL,LRRR] ++ fivePhases)
    {a p : Nat} {v : Cell} (h : Translates w blank a p v) (hp : 0<p) : 65536<a+p := by
  simp only [fivePhases,List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact CheckLRL.lower_bound h hp
  · exact CheckLRR.lower_bound h hp
  · exact CheckLRLL.lower_bound h hp
  · exact CheckLRRR.lower_bound h hp
  · exact CheckLLLRR.lower_bound h hp
  · exact CheckLLRRL.lower_bound h hp
  · exact CheckLLRRR.lower_bound h hp
  · exact CheckLRRLL.lower_bound h hp
  · exact CheckLRRRL.lower_bound h hp

theorem power_lower_bound (w : Word) (member : w ∈ [LRL,LRR,LRLL,LRRR] ++ fivePhases)
    {a p k : Nat} {v : Cell} {positive : 0<k} (h : Translates (power w k positive) blank a p v)
    (hp : 0<p) : 65536<a+p :=
  lower_bound w member ((same_translation _ _ _ _ _ _).mp h) hp

/-- A colour in the doubled alphabet can remain nonzero after the root wraps. -/
theorem different_read :
    old LRL blank 16=0 ∧ old (power LRL 2 (by decide)) blank 16=3 := by decide +kernel

#print axioms same_translation
#print axioms carries_long_read
#print axioms four_pairs
#print axioms onset
#print axioms lower_bound
#print axioms power_lower_bound
#print axioms different_read
#print axioms short_failures
#print axioms phase_failures
end TurmiteLean.Highways.Short
