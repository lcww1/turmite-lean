import TurmiteLean.Highways.SingleRight.Theorem

open TurmiteLean.Highways.SingleRight

#check @finite_seed
#check @least_period
#check @balanced_seed
#check @half_period
#check @from_blank
#check @checked_blank
#check @twelve_period

#print axioms execute
#print axioms total_circuits
#print axioms propagate
#print axioms half_iff
#print axioms period
#print axioms least_period
#print axioms half_period
#print axioms odd_unbalanced
#print axioms finite_seed
#print axioms balanced_seed
#print axioms from_blank
#print axioms checkEntry_iff
#print axioms checked_blank
#print axioms twelve_period

-- A concrete seed outside the published range and the even-length exception.
example : Highway (run 15 (seed (extreme 15 (by decide)))) 900 (2,2) :=
  least_period (seed_entry _) (odd_unbalanced _ rfl)

example : Highway (run 6 (seed (equalShares 6 (by decide) rfl))) 198 (1,1) :=
  half_period (seed_entry _) rfl

example : checkEntry twelve origin (seed twelve) patch = true := by decide

-- The observed length-12 blocks last 310 moves each but differ in order.
example : time twelve = 310 ∧ time twelve.flip = 310 := by
  rw [time_eq, time_eq]
  exact ⟨rfl, rfl⟩

-- The very same literal rule also has a different, primitive 310-move seed.
example : Highway (run 10 (seed (equalShares 10 (by decide) rfl))) 310 (1,1) :=
  half_period (seed_entry _) rfl
