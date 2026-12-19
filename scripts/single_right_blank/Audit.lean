import TurmiteLean.Highways.SingleRight.Ledger

open TurmiteLean.Highways.SingleRight

#check @Second.finite_seed
#check @Second.least_period
#check @Second.excludes_first
#check @Compression.Reached.sound
#check @Compression.all_entries
#check @Compression.tail
#check @Compression.row_sound
#check @Compression.refutation
#check @Compression.classification
#check @Compression.Ledger.checked
#check @Compression.Ledger.length65
#check @Compression.Ledger.length143
#check @Compression.Ledger.length283
#check @Compression.Ledger.refutation
#check @Compression.Ledger.classification

#print axioms least_period
#print axioms checkEntry_iff
#print axioms Second.execute
#print axioms Second.period_eq
#print axioms Second.total_circuits
#print axioms Second.decomposition
#print axioms Second.propagate
#print axioms Second.least_period
#print axioms Second.finite_seed
#print axioms Second.excludes_first
#print axioms Second.checkEntry_iff
#print axioms Compression.Reached.sound
#print axioms Compression.all_entries
#print axioms Compression.tail
#print axioms Compression.row_sound
#print axioms Compression.refutation
#print axioms Compression.classification
#print axioms Compression.Ledger.checked
#print axioms Compression.Ledger.refutation
#print axioms Compression.Ledger.classification

-- Canonical finite seeds using the three observed splits. These examples
-- are unconditional. The computations from blank are checked separately.
example : Highway (run 63 (Second.seed (m := 63) ⟨60,58,3,0,3,60,rfl,rfl,rfl⟩)) 5132 (2,2) :=
  Second.least_period (Second.seed_entry _)

example : Highway (run 141 (Second.seed (m := 141) ⟨0,138,140,138,1,1,rfl,rfl,rfl⟩)) 11372 (2,2) :=
  Second.least_period (Second.seed_entry _)

example : Highway (run 281 (Second.seed (m := 281) ⟨275,0,281,3,279,0,rfl,rfl,rfl⟩)) 22572 (2,2) :=
  Second.least_period (Second.seed_entry _)
