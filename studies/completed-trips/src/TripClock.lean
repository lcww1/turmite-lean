import TripHall
/-! LLRRL. The kth outward switch starts trip k. A site of ring strictly
greater than d+1 can only be read on one of the trips across ring d+1.
All times used as witness labels are counts of *completed* moves.
-/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns
open Ant Window
open scoped Classical
variable {d i j t : ℕ} {z : P}

theorem cross_tick (d t : ℕ) :
    crossesRing d (t+1) = crossesRing d t +
      if ringAt t = d+1 ∧ switch t then 1 else 0 := by
  rw [← totalSlots,← totalSlots]
  unfold slots
  have h : t ∉ ((Finset.range t).filter fun u => ringAt u = d+1 ∧ switch u) :=
    fun e => (Nat.lt_irrefl t) (Finset.mem_range.mp (Finset.mem_filter.mp e).1)
  rw [Finset.range_add_one,Finset.filter_insert]
  split <;> simp_all

def entries (d t : ℕ) := (crossesRing d t + 1)/2

theorem parity (d t : ℕ) :
    crossesRing d t % 2 = if d < row t then 1 else 0 := by
  induction t with
  | zero =>
    rw [← totalSlots,show row 0 = 0 by rfl];simp [slots]
  | succ t ih =>
    rw [cross_tick]
    by_cases e : switch t
    · have h := across e
      split_ifs at * <;> omega
    · rw [ite_eq_right (fun h => e h.2),stayRow e,add_zero];exact ih

theorem outward_step (d t : ℕ) :
    entries d (t+1) = entries d t + if row t = d ∧ row (t+1) = d+1 then 1 else 0 := by
  unfold entries
  rw [cross_tick]
  have p := parity d t
  by_cases e : switch t
  · have h := across e
    split_ifs at * <;> omega
  · rw [ite_eq_right (fun h => e h.2),stayRow e]
    split <;> omega

theorem rising (d : ℕ) : Monotone (entries d) := by
  apply monotone_nat_of_le_succ
  intro i; rw [outward_step];omega

theorem incident (i : ℕ) : ringAt i ≤ row i + 1 := by
  have h := Window.face_ends (pose_walk pose i)
  have a := (geometry (point i)).2.1
  have b := (geometry (point i)).2.2.1
  change faceOf (w i) = (ends (point i)).1 ∨ faceOf (w i) = (ends (point i)).2 at h
  unfold outer at a
  unfold inner at b
  unfold ringAt row
  split_ifs at a b <;> rcases h with e|e <;> rw [e] <;> omega

theorem on_trip (p : d+1 < ringAt i) :
    0 < entries d (i+1) ∧ entries d (i+1) = entries d i ∧
    crossesRing d (i+1) + 1 = 2 * entries d (i+1) := by
  have h := incident i
  have a := parity d i
  unfold entries
  rw [cross_tick,ite_eq_right (fun e => by omega)]
  split at a <;> omega

noncomputable def whenRead (z : P) (n : ℕ) : ℕ :=
  if p : ∃ u, n < pixel u z then Nat.find p else 0

theorem read_spec {n : ℕ} (h : n < pixel t z) :
    whenRead z n ≤ t ∧ n < pixel (whenRead z n) z ∧
    ∀ u < whenRead z n, pixel u z ≤ n := by
  have p : ∃ u, n < pixel u z := ⟨t,h⟩
  rw [whenRead,dite_eq_left p]
  exact ⟨Nat.find_min' p h,Nat.find_spec p,fun u k => le_of_not_gt (Nat.find_min p k)⟩

theorem read_site {n : ℕ} (hn : 0 < n) (h : n < pixel t z) :
    ∃ u, whenRead z n = u+1 ∧ point u = z ∧ pixel u z = n := by
  obtain ⟨_,a,b⟩ := read_spec h
  cases e : whenRead z n with
  | zero =>
    rw [e,show pixel 0 z = 1 by rfl] at a;omega
  | succ u =>
    have k := b u (by omega)
    rw [e,tick] at a
    split at a
    · next x => exact ⟨u,rfl,x.symm,by omega⟩
    · omega

theorem ordered {m n : ℕ} (le : m ≤ n) (h : n < pixel t z) :
    whenRead z m ≤ whenRead z n := (read_spec (lt_of_le_of_lt le (read_spec h).2.1)).1

theorem trip_bounds (p : d+1 < shell z) (h : 4 < pixel t z) :
    1 ≤ entries d (whenRead z 1) ∧ entries d (whenRead z 1) ≤ entries d (whenRead z 4) ∧
    entries d (whenRead z 4) ≤ entries d t := by
  refine ⟨?_,rising d (ordered (by decide) h),rising d (read_spec h).1⟩
  obtain ⟨u,l,e,_⟩ := read_site (n:=1) (by decide) (show 1 < pixel t z by omega)
  rw [l]
  exact (on_trip (i:=u) (d:=d) (by unfold ringAt;rw [e];exact p)).1

end TurmiteLean.Highways.PhaseOne.Returns
