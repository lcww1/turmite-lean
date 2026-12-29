import After39
namespace TurmiteLean.Highways.SingleRight.Blank

example : Highway (fun i => orbit (word 37) (6222103544 + i)) 2132 (2, -2) :=
  Checked39.least
example : Compression.HasPeriod 37 2132 := christmasCase39

#print axioms Checked39.grid_ok
#print axioms Checked39.strip_ok
#print axioms Checked39.recorded
#print axioms Checked39.least
#print axioms christmasCase39
#print axioms After39.removed
#print axioms After39.full_spec
#print axioms After39.size
#print axioms After39.low_spec
#print axioms After39.low_count
#print axioms After39.low_eq
#print axioms After39.nodup
#print axioms After39.additional
#print axioms After39.low_nodup
#print axioms After39.verified
#print axioms After39.finite_iff
#print axioms After39.first_iff
#print axioms After39.least_first_iff

end TurmiteLean.Highways.SingleRight.Blank
