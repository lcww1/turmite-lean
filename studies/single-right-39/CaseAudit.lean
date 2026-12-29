import TurmiteLean.Highways.SingleRight.Case39
namespace TurmiteLean.Highways.SingleRight.Blank

example : Highway (fun i => orbit (word 37) (6222103544 + i)) 2132 (2, -2) :=
  Checked39.least
example : Compression.HasPeriod 37 2132 := christmasCase39

#print axioms Checked39.grid_ok
#print axioms Checked39.strip_ok
#print axioms Checked39.recorded
#print axioms Checked39.least
#print axioms christmasCase39

end TurmiteLean.Highways.SingleRight.Blank
