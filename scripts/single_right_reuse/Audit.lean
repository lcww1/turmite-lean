import TurmiteLean.Highways.SingleRight.ReuseProgress
import TurmiteLean.Highways.SingleRight.Rejoin
import TurmiteLean.Highways.SingleRight.Window

open TurmiteLean.Highways.SingleRight
open KernelMachine.Quick

#print axioms fourth
#print axioms reuse
#print axioms transfer
#print axioms reuseAcross
#print axioms Window.copy
#print axioms Window.outside
#print axioms Shared.sound
#print axioms Shared.split
#print axioms Shared.rejoined
#print axioms changed
#print axioms one
#print axioms fast_eq
#print axioms block
#print axioms join
#print axioms KernelMachine.Quick.blank
#print axioms Blank.Checked12.least
#print axioms Blank.Checked14.least
#print axioms Blank.Checked30.least
#print axioms Blank.Checked33.least
#print axioms Blank.Checked49.least
#print axioms Blank.Checked50.least
#print axioms Blank.Checked53.least
#print axioms Blank.Checked98.least
#print axioms Blank.Checked103.least
#print axioms Blank.Checked129.least
#print axioms Blank.Checked150.least
#print axioms Blank.Checked158.least
#print axioms Blank.Checked175.least
#print axioms Blank.Checked177.least
#print axioms Blank.Checked185.least
#print axioms Blank.Checked204.least
#print axioms Blank.Checked208.least
#print axioms Blank.Checked225.least
#print axioms Blank.Checked242.least
#print axioms Blank.Checked248.least
#print axioms Blank.Checked275.least
#print axioms Blank.Checked285.least
#print axioms Blank.Checked290.least
#print axioms Blank.Checked311.least
#print axioms Blank.Reuse.batch_spec
#print axioms Blank.Reuse.additional
#print axioms Blank.Reuse.count
#print axioms Blank.Reuse.nodup
#print axioms Blank.Reuse.below65
#print axioms Blank.Reuse.verified
#print axioms Blank.Reuse.finite_iff
#print axioms Blank.Reuse.failure_location
#print axioms Blank.Reuse.classification
#print axioms Blank.Reuse.iff_exception
#check Shared.split
#check Shared.rejoined
#check Blank.Checked12.least
#check Blank.Reuse.count
#check Blank.Reuse.below65
#check Blank.Reuse.verified
#check Blank.Reuse.finite_iff
#check Blank.Reuse.classification
#check Blank.Reuse.iff_exception
