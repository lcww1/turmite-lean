import Strip
import Conclusion

namespace TurmiteLean.Highways.GrowingStrips.West.ExpansionProof

theorem samples (j : Nat) :
    (orbit word (6572617+j*(2536+32*j))).cell.1 = -167+(-2)*(j:Int) :=
  (circuit entrance_verified).sample j

theorem exclusion : ¬ Expansion.Tail X := (circuit entrance_verified).exclude

theorem horizontal_from_blank :
    Expansion.Rate (fun t => (X t).natAbs * (X t).natAbs) 4 32 :=
  horizontal entrance_verified

end TurmiteLean.Highways.GrowingStrips.West.ExpansionProof
