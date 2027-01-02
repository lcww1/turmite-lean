import FrontTrack
namespace WordAnt.Paired
open Sharp Discount

/-- The codes are site marks, room membership facts and the two possible pairs. -/
def strong (r : Row) : Bool :=
  Nat.ble 106 r.c || has r.known 16649 || has r.known 16651 ||
    has r.known 16642 || has r.known 17154 || has r.known 17162 ||
    has r.known 16125 || has r.known 17149 || has r.known 17165 || has r.known 16141 ||
    has r.known 16658 || has r.known 16666 || has r.known 16674 || has r.known 18725 ||
    has r.known 16659 || has r.known 17690 || has r.known 15637 || has r.known 16682 ||
    (has r.known 16146 && (has r.known 16154 || has r.known 16170))

end WordAnt.Paired
