import Support
import Onset

/-!
# LRRLRLLR at the entrance witness

The attribution to blank is conditional. Gate requires the observed
pose and colours in the forward rays. Only the area calculations also
need old visitation bits and the previous departure count.
-/
namespace TurmiteLean.Highways.Reserve.Early

variable (entry : Gate (orbit word anchor))
include entry

theorem exact_path (s : Nat) :
    (∃ p d,0<p ∧ PosAfter s p d) ↔ 3623949267462≤s :=
  path_onset entry s

theorem exact_pose (s : Nat) :
    (∃ p d,0<p ∧ PosAfter s p d ∧ FaceAfter s p) ↔ 3623949267463≤s :=
  pose_onset entry s

theorem exact_event (s : Nat) :
    (∃ p d,0<p ∧ PosAfter s p d ∧ FaceAfter s p ∧ ReadAfter s p) ↔ 3623949267463≤s :=
  full_onset entry s

theorem least_translation :
    PosAfter 3623949267462 1580 (8,-8) ∧
    FaceAfter 3623949267463 1580 ∧ ReadAfter 3623949267463 1580 ∧
    ∀ s p d,0<p → PosAfter s p d →
       ∃ k : Nat,0<k ∧ p=1580*k ∧ d=(8*(k:Int),-8*(k:Int)) :=
  ⟨path entry,faces entry,reads entry,fun _ _ _ h e => vector entry h e⟩

theorem head_samples :
    (orbit word 3623952824064).observe=⟨(19720,-31748),.south,0⟩ ∧
    (orbit word 4000000000000).observe=⟨(1904056062,-1904068082),.north,1⟩ ∧
    (orbit word 8000000000000).observe=⟨(22157220616,-22157232638),.north,2⟩ :=
  ⟨head3623952824064 (arrival entry),head4000000000000 (arrival entry),
   head8000000000000 (arrival entry)⟩

variable (known : OldMask anchor)
include known

theorem area_law (i : Nat) :
    Area (3623949267463+i+1580)=Area (3623949267463+i)+196 :=
  lap.history (history_start entry known) i

theorem area_samples (initial : fresh launch anchor=623385418) :
    HasSize (Territory 3623952824064) 623826625 ∧
    HasSize (Territory 4000000000000) 47272716825 ∧
    HasSize (Territory 8000000000000) 543475248449 := by
  have hit:=history_start entry known
  have total:=(history_total entry known).trans initial
  exact ⟨area3623952824064 hit total,area4000000000000 hit total,area8000000000000 hit total⟩

end TurmiteLean.Highways.Reserve.Early
#print axioms TurmiteLean.Highways.Reserve.Early.exact_path
#print axioms TurmiteLean.Highways.Reserve.Early.exact_pose
#print axioms TurmiteLean.Highways.Reserve.Early.exact_event
#print axioms TurmiteLean.Highways.Reserve.Early.least_translation
#print axioms TurmiteLean.Highways.Reserve.Early.head_samples
#print axioms TurmiteLean.Highways.Reserve.Early.area_law
#print axioms TurmiteLean.Highways.Reserve.Early.area_samples
