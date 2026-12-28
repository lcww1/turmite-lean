import Limits

#print axioms Expansion.Law.locate
#print axioms Expansion.Certificate.stages
#print axioms Expansion.Certificate.sample
#print axioms Expansion.Certificate.exclude
#print axioms Expansion.Law.squeeze
#print axioms StripMotion.physical
#print axioms StripMotion.departed
#print axioms StripMotion.distinct
#print axioms StripMotion.visited
#print axioms StripMotion.radius_bound
#print axioms StripMotion.box_distinct
#print axioms StripMotion.box_length
#print axioms StripMotion.Square.circuit
#print axioms StripMotion.Square.carry
#print axioms StripMotion.Square.confined
#print axioms StripMotion.Square.filled
#print axioms StripMotion.Square.area_rate
#print axioms StripMotion.Square.radius_rate
#print axioms StripMotion.Band.coverage
#print axioms StripMotion.LLLLLRLL.circuit
#print axioms StripMotion.LLLLLRLL.coverage
#print axioms StripMotion.LLLLLRLL.samples
#print axioms StripMotion.LLLLLRLL.exclusion
#print axioms StripMotion.LLLLLRLL.squared_radius
#print axioms StripMotion.LLLLLRLL.discoveries
#print axioms StripMotion.LLLLRLLL.circuit
#print axioms StripMotion.LLLLRLLL.coverage
#print axioms StripMotion.LLLLRLLL.samples
#print axioms StripMotion.LLLLRLLL.exclusion
#print axioms StripMotion.LLLLRLLL.squared_radius
#print axioms StripMotion.LLLLRLLL.discoveries
#print axioms StripMotion.LRRRLLLR.circuit
#print axioms StripMotion.LRRRLLLR.coverage
#print axioms StripMotion.LRRRLLLR.samples
#print axioms StripMotion.LRRRLLLR.exclusion
#print axioms StripMotion.LRRRLLLR.squared_radius
#print axioms StripMotion.LRRRLLLR.discoveries
#print axioms StripMotion.limits

namespace StripMotion.LLLLLRLL

-- Replace the exit counts by zeros while retaining the actual entrance.
example : band.areaCheck s0 ⟨s17.head,0⟩ 0 8 = false := by decide +kernel

-- The first lap costs 2972, so advancing the clock by one extra move is invalid.
example : witness.duration 0 0 ≠ 2973 := by decide +kernel

-- An eight-turn word shifted to put R first departs in the opposite direction.
def shifted : Word := ⟨8, by decide, fun n => n == 0⟩
example : location word 1 ≠ location shifted 1 := by decide +kernel
end StripMotion.LLLLLRLL
