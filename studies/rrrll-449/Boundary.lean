import Main

/- Equality in Josh Miller's prefix price test. Uses his Homing Ants at
   676973e and the Atlas transfer at 0cd7bc4. See LICENSE and NOTICE.
   Blank phase zero throughout. -/
open WordAnt Finset
namespace AtlasBridge.Boundary
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {n : ℕ} [NeZero n]

-- The sum of all crossings at sites along one coordinate line has the
-- parity of the change of side of that line.
theorem line (W : Word n) (s : State n) (zero : ∀ z, s.phase z = 0)
    (D : Finset Site) (T : ℕ) (cover : ∀ t < T, (run W s t).site ∈ D)
    (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (k : ℤ) :
    ((∑ z ∈ D.filter (fun z => f z = k), lefts W (visits W s T z)) +
        (if k ≤ f (roomAt W s 0) then 1 else 0)) % 2 =
        if k ≤ f (roomAt W s T) then 1 else 0 := by
  induction T with
  | zero => simp [visits, lefts]; split <;> decide
  | succ t ih =>
    specialize ih fun i hi => cover i (by omega)
    let x := (run W s t).site
    have hx : x ∈ D := cover t (by omega)
    have ph : W (Fin.ofNat n (visits W s t x)) = letterAt W s t := by
      unfold letterAt
      rw [phase_run, zero, zero_add]
    have upd (z : Site) : lefts W (visits W s (t+1) z) =
        lefts W (visits W s t z) +
        if x = z then (if letterAt W s t = .L then 1 else 0) else 0 := by
      rw [visits_succ]
      by_cases h : x = z
      · subst z
        change lefts W (visits W s t x + if x = x then 1 else 0) = _
        simp only [ite_true, lefts_succ, ph]
      · simp [show (run W s t).site ≠ z from h, h]
    simp only [upd, sum_add_distrib, sum_ite_eq, mem_filter, hx, true_and, roomAt_succ]
    have c : Corner x (roomAt W s t) := corner_room _ _
    have a : f x = f (roomAt W s t) ∨ f x = f (roomAt W s t) + 1 := by
      rcases axis with rfl|rfl
      · exact c.1
      · exact c.2
    have b : f (opp x (roomAt W s t)) = 2 * f x - 1 - f (roomAt W s t) := by
      rcases axis with rfl|rfl <;> rfl
    by_cases l : letterAt W s t = .L
    · simp only [l, ite_true, show (run W s t).site = x from rfl, b]
      split_ifs at * <;> omega
    · simpa [l] using ih

def strip (f : Site → ℤ) (h : Site) (j : ℕ) := {r : Site | j ≤ (f r - f h).natAbs}
def outer (f : Site → ℤ) (h : Site) (j : ℕ) := {r | r ∈ strip f h (j+1) ∧ col r = col h}

theorem axisBound (W : Word n) (s : State n) (zero : ∀ z, s.phase z = 0)
    (T j : ℕ) (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) :
    (f (roomAt W s T) - f (roomAt W s 0)).natAbs ≤ j +
      ((touched W s T (outer f (roomAt W s 0) j)).filter fun z =>
        Odd (lefts W (visits W s T z))).card := by
  classical
  let D := (range T).image fun t => (run W s t).site
  have cover : ∀ t < T, (run W s t).site ∈ D :=
    fun t ht => mem_image.mpr ⟨t,mem_range.mpr ht,rfl⟩
  let a := f (roomAt W s 0)
  let b := f (roomAt W s T)
  let c := max (a-j) (min b (a+j))
  have sub : Ioc (min c b) (max c b) ⊆
      ((touched W s T (outer f (roomAt W s 0) j)).filter fun z =>
        Odd (lefts W (visits W s T z))).image f := by
    intro k hk
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hk
    have sep : k ≤ a-j ∨ a+j < k := by unfold c at *; omega
    by_contra none
    have ev : Even (∑ z ∈ D.filter (fun z => f z = k), lefts W (visits W s T z)) := by
      apply Finset.even_sum
      intro z hz
      obtain ⟨zd,zk⟩ := mem_filter.mp hz
      apply Nat.not_odd_iff_even.mp
      intro odd
      apply none
      refine mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_filter.mpr ⟨zd,?_⟩,odd⟩,zk⟩
      obtain ⟨t,_,tx⟩ := mem_image.mp zd
      have cr : Corner z (roomAt W s t) := tx ▸ corner_room _ _
      by_cases h : roomAt W s t ∈ strip f (roomAt W s 0) (j+1)
      · exact ⟨_,⟨h,col_roomAt W s t⟩,cr⟩
      refine ⟨opp z (roomAt W s t),⟨?_,(col_opp _ _).trans (col_roomAt W s t)⟩,corner_opp cr⟩
      change ¬ j+1 ≤ (f (roomAt W s t) - f (roomAt W s 0)).natAbs at h
      change j+1 ≤ (f (opp z (roomAt W s t)) - f (roomAt W s 0)).natAbs
      unfold a at sep
      rcases axis with rfl|rfl <;> simp only [Corner,opp] at * <;> omega
    have p := line W s zero D T cover f axis k
    rw [Nat.even_iff] at ev
    change (_ + (if k ≤ a then 1 else 0)) % 2 = if k ≤ b then 1 else 0 at p
    unfold c at lo hi
    split_ifs at p <;> omega
  have h := (card_le_card sub).trans card_image_le
  rw [Int.card_Ioc] at h
  change (b-a).natAbs ≤ _
  unfold c at h
  omega

end AtlasBridge.Boundary
