import Bound0
import Bound1
import Bound2
import Bound3
import Bound4
import Bound5
import Bound6
import Bound7
import Bound8
import Bound9
import Bound10
import Bound11
import Bound12
import Bound13
namespace Four
theorem residual (p : Place) (hp : p ∈ places) : -792 ≤ delta p ∧ delta p ≤ 792 := by
  have allOK : contacts.all residualOK = true := by
    simp only [contacts,List.all_cons,List.all_nil,Bool.and_true,bound0,bound1,bound2,bound3,bound4,bound5,bound6,bound7,bound8,bound9,bound10,bound11,bound12,bound13]
  obtain ⟨c,hc,ht⟩ := List.mem_flatMap.mp hp
  obtain ⟨t,hitT,rfl⟩ := List.mem_map.mp ht
  have hh : residualOK c = true := List.all_eq_true.mp allOK c hc
  have v := of_decide_eq_true (List.all_eq_true.mp hh t hitT)
  simpa only [err,incident_eq,delta] using v
end Four
