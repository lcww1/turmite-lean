import Certificate

namespace SixSkips

set_option maxHeartbeats 4000000 in
theorem valid_certificate : certificate.all (valid certificate) = true := by decide +kernel

theorem six_skips {n : Nat} {s : State} (r : Reach n s)
    (hn : n ≥ 19) (done : finished s = true) : 6 ≤ s.skips :=
  six_of_valid certificate (by decide +kernel) valid_certificate r hn done

#print axioms six_skips
end SixSkips
