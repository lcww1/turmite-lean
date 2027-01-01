import Verified
import Lower
import Upper

namespace Parity

/-- All seven visit totals end in phase one. Each of the two sets
    {2,5} and {1,3,4,6} has average visit count 5*k+1, as does site 0.
    The lower bound holds on that class and is attained with equal counts. -/
theorem parity (k : Nat) (hk : 2 ≤ k) :
    (∀ t, Path 0 finish t → balanced k t → minimum k ≤ t.skips) ∧
    (∃ t, Path 0 finish t ∧ equalCounts k t ∧ balanced k t ∧ t.skips = minimum k) := by
  obtain ⟨s,p,e,q⟩ := sharp k hk
  exact ⟨fun _ path bal => lower verified hk path bal, s,p,e,equal_balanced e,q⟩

#print axioms parity
end Parity
