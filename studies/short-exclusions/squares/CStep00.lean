import CStates
namespace StripMotion.LRRRLLLR
open StripGeometry
set_option maxRecDepth 65536
set_option maxHeartbeats 30000000
set_option Elab.async false
theorem move0 : run (raw word.cyclic) (Packed.inflate frame p0) 1024 = Packed.inflate frame p1 :=
  from_packed (by decide +kernel)
theorem move1 : run (raw word.cyclic) (Packed.inflate frame p1) 1024 = Packed.inflate frame p2 :=
  from_packed (by decide +kernel)
theorem move2 : run (raw word.cyclic) (Packed.inflate frame p2) 1024 = Packed.inflate frame p3 :=
  from_packed (by decide +kernel)
theorem move3 : run (raw word.cyclic) (Packed.inflate frame p3) 1024 = Packed.inflate frame p4 :=
  from_packed (by decide +kernel)
theorem move4 : run (raw word.cyclic) (Packed.inflate frame p4) 1024 = Packed.inflate frame p5 :=
  from_packed (by decide +kernel)
theorem move5 : run (raw word.cyclic) (Packed.inflate frame p5) 1024 = Packed.inflate frame p6 :=
  from_packed (by decide +kernel)
theorem move6 : run (raw word.cyclic) (Packed.inflate frame p6) 1024 = Packed.inflate frame p7 :=
  from_packed (by decide +kernel)
theorem move7 : run (raw word.cyclic) (Packed.inflate frame p7) 1024 = Packed.inflate frame p8 :=
  from_packed (by decide +kernel)
theorem move8 : run (raw word.cyclic) (Packed.inflate frame p8) 1024 = Packed.inflate frame p9 :=
  from_packed (by decide +kernel)
theorem move9 : run (raw word.cyclic) (Packed.inflate frame p9) 1024 = Packed.inflate frame p10 :=
  from_packed (by decide +kernel)
theorem move10 : run (raw word.cyclic) (Packed.inflate frame p10) 1024 = Packed.inflate frame p11 :=
  from_packed (by decide +kernel)
theorem move11 : run (raw word.cyclic) (Packed.inflate frame p11) 1024 = Packed.inflate frame p12 :=
  from_packed (by decide +kernel)
theorem move12 : run (raw word.cyclic) (Packed.inflate frame p12) 1024 = Packed.inflate frame p13 :=
  from_packed (by decide +kernel)
theorem move13 : run (raw word.cyclic) (Packed.inflate frame p13) 1024 = Packed.inflate frame p14 :=
  from_packed (by decide +kernel)
theorem move14 : run (raw word.cyclic) (Packed.inflate frame p14) 1024 = Packed.inflate frame p15 :=
  from_packed (by decide +kernel)
theorem move15 : run (raw word.cyclic) (Packed.inflate frame p15) 1024 = Packed.inflate frame p16 :=
  from_packed (by decide +kernel)
theorem move16 : run (raw word.cyclic) (Packed.inflate frame p16) 1024 = Packed.inflate frame p17 :=
  from_packed (by decide +kernel)
theorem move17 : run (raw word.cyclic) (Packed.inflate frame p17) 1024 = Packed.inflate frame p18 :=
  from_packed (by decide +kernel)
theorem move18 : run (raw word.cyclic) (Packed.inflate frame p18) 1024 = Packed.inflate frame p19 :=
  from_packed (by decide +kernel)
theorem move19 : run (raw word.cyclic) (Packed.inflate frame p19) 1024 = Packed.inflate frame p20 :=
  from_packed (by decide +kernel)
theorem move20 : run (raw word.cyclic) (Packed.inflate frame p20) 1024 = Packed.inflate frame p21 :=
  from_packed (by decide +kernel)
theorem move21 : run (raw word.cyclic) (Packed.inflate frame p21) 1024 = Packed.inflate frame p22 :=
  from_packed (by decide +kernel)
end StripMotion.LRRRLLLR
