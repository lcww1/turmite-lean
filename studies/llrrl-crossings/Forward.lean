import Approach

/-! A bound that survives all intermediate activity until a specified
radius. A site absent from the earlier prefix costs at most 95 instead of 99. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne
open Memory Short MillerMirror
open Window

def readTimes (d T : ℕ) :=
  (Finset.range T).filter fun t => d < shell (Window.walk world t).p

theorem as_times (d T : ℕ) : I d T = (readTimes d T).card := by
  unfold readTimes
  rw [Finset.card_eq_sum_card_fiberwise (f := fun t => (Window.walk world t).p)
    (t := band d T)]
  · unfold I total
    apply Finset.sum_congr rfl
    intro p hp
    have v := (Finset.mem_filter.mp hp).2
    unfold Window.readsOf
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro t _
    grind
  · intro t ht
    have ht := Finset.mem_filter.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ ht.1, ht.2⟩

theorem elapsed {t T : ℕ} (d : ℕ) (le : t ≤ T) :
    H d t + I d T ≤ H d T + I d t := by
  classical
  let faces (u : ℕ) := (Finset.range u).filter fun i => faceOf (Window.walk world i) ∈ outside d
  have sub : faces t ∪ readTimes d T ⊆ faces T := by
    intro i hi
    rcases Finset.mem_union.mp hi with a|a
    · exact Finset.filter_subset_filter _ (Finset.range_mono le) a
    obtain ⟨mem,h⟩ := Finset.mem_filter.mp a
    refine Finset.mem_filter.mpr ⟨mem,?_⟩
    apply Window.expand_far d
    have k := Window.ends_neighbour (Window.walk world i).p
    have p := (touches (d+1) _).mpr h
    rcases Window.face_ends (Window.pose_walk pose i) with e | e <;>
      rw [e] <;> rcases p with p | p
    · exact .inl p
    · exact .inr ⟨_,p,k.symm⟩
    · exact .inr ⟨_,p,k⟩
    · exact .inl p
  have both : faces t ∩ readTimes d T ⊆ readTimes d t := by
    intro i hi
    obtain ⟨a,c⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp a).1,(Finset.mem_filter.mp c).2⟩
  rw [as_times,as_times]
  exact (Finset.card_union_add_card_inter (faces t) (readTimes d T)).symm.le.trans
    (Nat.add_le_add (Finset.card_le_card sub) (Finset.card_le_card both))

theorem cycle_bound {t T : ℕ} (d : ℕ) (le : t ≤ T) :
    495*C d T + 2*I d t ≤ 200*I d T + 190*(band d T).card + 8*(band d t).card := by
  classical
  have sub : band d t ⊆ band d T :=
    Finset.filter_subset_filter _ (Finset.image_subset_image (Finset.range_mono le))
  have early : I d t = ∑ z ∈ band d T, readsOf world t z := by
    refine Finset.sum_subset sub ?_
    intro z hz no
    exact (not_seen t z (fun a => no (Finset.mem_filter.mpr ⟨a,(Finset.mem_filter.mp hz).2⟩))).1
  have size : 190*(band d T).card = ∑ _z ∈ band d T, 190 := by simp [Nat.mul_comm]
  have old : 8*(band d t).card =
      ∑ z ∈ band d T, if z ∈ band d t then 8 else 0 := by
    have eq : (band d T).filter (· ∈ band d t) = band d t := by
      ext z
      simp only [Finset.mem_filter]
      exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
    rw [← Finset.sum_filter,eq]
    simp [Nat.mul_comm]
  rw [early,size,old,C,I,total,total,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun z hz => ?_
  have h := site_clock world T z
  rw [show weight (world.v z) = 2 from rfl] at h
  split
  · have mono : readsOf world t z ≤ readsOf world T z :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono le))
    omega
  · rename_i no
    have a := (not_seen t z (fun u => no (Finset.mem_filter.mpr
      ⟨u,(Finset.mem_filter.mp hz).2⟩))).1
    by_cases b : 4 ≤ readsOf world T z
    · omega
    interval_cases readsOf world T z <;> omega

theorem forward_cut {t T d : ℕ} (le : t ≤ T)
    (enough : 95*(band d T).card + 4*(band d t).card ≤ H d t) : Good d T := by
  have := cycle_bound d le
  have := elapsed d le
  have := I_le d T
  unfold Good; omega

/-- Number of possible sites outside the origin box, inside a centred
square of site radius a. A strict record R uses a = R-1 for its reads. -/
def capacity (a d : ℕ) := (2*a+1)^2 - 4*d*d

theorem capacity_bound {a d T : ℕ} (small : d ≤ a)
    (limit : ∀ u < T, R u ≤ a) : (band d T).card ≤ capacity a d := by
  let s := Finset.Icc (-(a:ℤ)) (a:ℤ)
  have box_in : box d ⊆ s ×ˢ s := by
    intro z hz
    simp only [box,s,Finset.mem_product,Finset.mem_Icc] at *
    omega
  have incl : band d T ⊆ (s ×ˢ s) \ box d := by
    intro z hz
    obtain ⟨mem,big⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_sdiff.mpr ⟨?_,fun c => (not_lt_of_ge ((box_iff z d).mp c)) big⟩
    obtain ⟨t,htime,rfl⟩ := Finset.mem_image.mp mem
    have x : Ant.norm (Window.walk world t).p ≤ R t := by
      change Ant.norm (Window.walk (Uniform.world 1) t).p ≤ Uniform.R 1 t
      rw [Uniform.pose_at]
      exact Uniform.distance 1 le_rfl
    have := limit t (Finset.mem_range.mp htime)
    simp only [s,Finset.mem_product,Finset.mem_Icc]
    unfold Ant.norm at x
    omega
  have side : s.card = 2*a+1 := by simp [s,Int.card_Icc];omega
  exact (Finset.card_le_card incl).trans_eq (by
    rw [Finset.card_sdiff_of_subset box_in,box_size,Finset.card_product,side,capacity,sq])

theorem forward_record {t T d a b : ℕ} (ht : First T) (le : t ≤ T)
    (old : R t ≤ b) (top : R T ≤ a+1) (da : d ≤ a) (db : d ≤ b)
    (many : 95*capacity a d + 4*capacity b d ≤ H d t) : Good d T := by
  apply forward_cut le
  have first : ∀ u < T, R u ≤ a := by
    intro u ut
    by_cases x : u = 0
    · subst u
      rw [show R 0 = 0 by decide +kernel]
      omega
    have := ht.2 u (by omega) ut
    omega
  have c := capacity_bound da first
  have e := capacity_bound (T:=t) db (fun u h => (radius_mono h.le).trans old)
  omega

/-- The clocks are explicit inputs. This result does not compute any
trajectory, assume an arrival time or constrain the intervening turns. -/
theorem through_fifty {t T : ℕ} (old : R t ≤ 36)
    (a : 952411 ≤ H 23 t) (b : 724315 ≤ H 24 t)
    (ht : First T) (large : 36 < R T) (top : R T ≤ 50) :
    ∀ d, 2*d < R T → Good d T := by
  have le : t ≤ T := by
    by_contra! h
    have := radius_mono h.le
    omega
  intro d hd
  apply forward_record (a:=49) (b:=36) ht le old top (by omega) (by omega)
  by_cases small : d ≤ 23
  · have := H_anti small t
    unfold capacity
    norm_num
    omega
  · rw [show d = 24 by omega]
    exact b

end TurmiteLean.Highways.PhaseOne
