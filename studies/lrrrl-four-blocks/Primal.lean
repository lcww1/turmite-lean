import Grid
import FaceA
import FaceC
import FaceD
import FaceE
import FaceF
import FaceH
namespace Four
set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

def chosen : Weights := [
  ((⟨2,1,3,3,16⟩,4),79),
  ((⟨2,1,3,3,16⟩,5),-29),
  ((⟨2,1,3,3,16⟩,9),43),
  ((⟨2,1,3,3,16⟩,10),-22),
  ((⟨2,1,3,3,16⟩,11),-7),
  ((⟨2,1,3,3,16⟩,12),-7),
  ((⟨2,1,3,3,16⟩,13),-7),
  ((⟨2,3,3,1,16⟩,1),9),
  ((⟨2,3,3,1,16⟩,2),9),
  ((⟨2,3,3,1,16⟩,3),9),
  ((⟨2,3,3,1,16⟩,4),33),
  ((⟨2,3,3,1,16⟩,5),-26),
  ((⟨2,3,3,1,16⟩,9),12),
  ((⟨2,3,3,1,16⟩,10),-30),
  ((⟨2,3,3,1,16⟩,11),-14),
  ((⟨2,3,3,1,16⟩,12),-14),
  ((⟨2,3,3,1,16⟩,13),-14),
  ((⟨2,3,3,1,16⟩,14),3),
  ((⟨4,1,5,3,11⟩,0),47),
  ((⟨4,1,5,3,11⟩,1),12),
  ((⟨4,1,5,3,11⟩,2),12),
  ((⟨4,1,5,3,11⟩,3),12),
  ((⟨4,1,5,3,11⟩,4),39),
  ((⟨4,1,5,3,11⟩,5),-9),
  ((⟨4,3,5,1,11⟩,0),28),
  ((⟨4,3,5,1,11⟩,4),32),
  ((⟨4,3,5,1,11⟩,6),-16),
  ((⟨4,3,5,1,11⟩,7),-16),
  ((⟨4,3,5,1,11⟩,8),-16),
  ((⟨3,2,4,0,16⟩,0),-17),
  ((⟨3,2,4,0,16⟩,1),16),
  ((⟨3,2,4,0,16⟩,2),16),
  ((⟨3,2,4,0,16⟩,3),16),
  ((⟨3,2,4,0,16⟩,4),167),
  ((⟨3,2,4,0,16⟩,5),-73),
  ((⟨3,2,4,0,16⟩,9),132),
  ((⟨3,2,4,0,16⟩,10),-72),
  ((⟨3,2,4,0,16⟩,11),-13),
  ((⟨3,2,4,0,16⟩,12),-13),
  ((⟨3,2,4,0,16⟩,13),-13),
  ((⟨2,2,5,0,11⟩,0),16),
  ((⟨2,2,5,0,11⟩,1),19),
  ((⟨2,2,5,0,11⟩,2),19),
  ((⟨2,2,5,0,11⟩,3),19),
  ((⟨2,2,5,0,11⟩,4),23),
  ((⟨0,2,3,0,16⟩,4),158),
  ((⟨0,2,3,0,16⟩,9),158),
  ((⟨4,2,7,0,11⟩,1),48),
  ((⟨4,2,7,0,11⟩,2),48),
  ((⟨4,2,7,0,11⟩,3),48),
  ((⟨4,2,7,0,11⟩,4),100),
  ((⟨4,2,7,0,11⟩,5),-102),
  ((⟨4,2,7,0,11⟩,9),4)]

def cap (s : Nat) : Int := [158,0,145,187,240,117,0,-2].getD s 0

theorem allowed : Allowed chosen := by
  have h : chosen.all (fun z => decide (z.1 ∈ places)) = true := by decide +kernel
  intro z hz
  exact of_decide_eq_true (List.all_eq_true.mp h z hz)

theorem constants : demand chosen = 856 ∧ norm chosen = 1916 ∧ total cap = 845 := by
  decide +kernel

theorem grid0 : GridOK chosen 0 = true := by decide +kernel
theorem grid1 : GridOK chosen 1 = true := by decide +kernel
theorem grid2 : GridOK chosen 2 = true := by decide +kernel
theorem grid3 : GridOK chosen 3 = true := by decide +kernel
theorem grid4 : GridOK chosen 4 = true := by decide +kernel
theorem grid5 : GridOK chosen 5 = true := by decide +kernel
theorem grid6 : GridOK chosen 6 = true := by decide +kernel
theorem grid7 : GridOK chosen 7 = true := by decide +kernel

theorem zero (f : Face) (e : f.weights = [[],[],[],[]]) (h : Trace) :
    score f h = 0 := by
  induction h with
  | nil => rfl
  | cons u h ih =>
    have z : weight f u = 0 := by
      have a : (f.weights.getD u.i []) = [] := by
        rw [e]
        rcases u with ⟨i,t,b⟩
        match i with
        | 0 | 1 | 2 | 3 | _+4 => rfl
      unfold weight
      rw [a]
      simp [List.getD]
    change weight f u + score f h = 0
    rw [z,ih,Int.add_zero]

theorem supply : Caps chosen cap := by
  intro s hs h leg
  have cases8 : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 := by omega
  rcases cases8 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · rw [translate grid0 leg]
    exact uppera leg
  · rw [translate grid1 leg]
    rw [zero _ (by rfl)];exact Int.le_refl 0
  · rw [translate grid2 leg]
    exact upperc leg
  · rw [translate grid3 leg]
    exact upperd leg
  · rw [translate grid4 leg]
    exact uppere leg
  · rw [translate grid5 leg]
    exact upperf leg
  · rw [translate grid6 leg]
    rw [zero _ (by rfl)];exact Int.le_refl 0
  · rw [translate grid7 leg]
    exact upperh leg

theorem obstruction (hs : Nat → Trace) (leg : ∀ s, s < 8 → Legal s (hs s))
    (m : Matching hs) : False := by
  have b := below supply hs leg
  rw [demand_eq chosen allowed hs m] at b
  have := constants
  omega
#print axioms supply
#print axioms obstruction
end Four
