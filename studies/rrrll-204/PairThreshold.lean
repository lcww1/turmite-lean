import PairClock
import PairTrack
open Finset AtlasBridge.Boundary
namespace WordAnt.Paired
open Interior (FullWall fitsFull completeWall)
open Discount
open Frontier (Clear)
open Sharp (slot)
open RoomBound
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000

def need : ℕ → ℕ
  | 0 => 0
  | i+1 => need i + 2 * ((3 * need i + 39 * i + (if i = 0 then 54 else 223)) / 54) - 1

set_option maxRecDepth 5000 in
theorem value : need 205 = 406849938613 := by decide +kernel

theorem entered (s : State 5) (T : ℕ) (S : Set Site)
    (a : roomAt RRRLL s 0 ∉ S) (b : roomAt RRRLL s T ∈ S) :
    1 ≤ entries RRRLL s T S := by
  induction T with
  | zero => contradiction
  | succ t ih =>
    unfold entries
    rw [sum_range_succ]
    by_cases k : roomAt RRRLL s t ∈ S
    · exact (ih k).trans (Nat.le_add_right _ _)
    · simp [k,b]

theorem lower {l : ℕ → Option Sharp.Row} (book : Frontier.Verified l)
    (testAll : ∀ {i r}, l i = some r → strong r = true)
    (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool)
    (s : State 5) (zero : ∀ z, s.phase z = 0) (T : ℕ)
    (endL : AfterL RRRLL s T) (fresh : Fresh RRRLL (run RRRLL s T)) (clear : Clear RRRLL (run RRRLL s T))
    (aheadRoom : ∀ v : ℕ, v < 205 → slot (run RRRLL s T).site (run RRRLL s T).dir 4 4 ∈ beyond f pos (roomAt RRRLL s 0) v)
    (twin : Pair RRRLL (run RRRLL s T) → Twin f pos s T)
    (detail : ∀ v : ℕ, v+2 < 205 → Detail RRRLL (run RRRLL s T) (beyond f pos (roomAt RRRLL s 0) v))
    (front : ∃ y, Edge f pos (roomAt RRRLL s 0) y ∧ visits RRRLL s T y = 3)
    (j i : ℕ) (rangeLimit : j+i ≤ 205)
    (hd : (j : ℤ)+i ≤ height f pos (roomAt RRRLL s 0) (roomAt RRRLL s T)) :
    need i ≤ countAt f pos s T j := by
  induction i generalizing j with
  | zero => exact Nat.zero_le _
  | succ i ih =>
    let h := roomAt RRRLL s 0
    let S := beyond f pos h j
    have ho : rightRoom s.site s.dir ∉ S := homeOut _ _ _ _
    have yes : roomAt RRRLL s T ∈ S := ⟨by unfold h; omega, col_roomAt _ _ _⟩
    have bal : countAt f pos s T j + 1 = countAt f pos s T (j+1) + 2 * entries RRRLL s T S := by
      have g := balance f axis pos s T j
      dsimp only at g
      rwa [ite_eq_left yes] at g
    have prev := ih (j+1) (by omega) (by omega)
    rw [need]
    by_cases i0 : i = 0
    · subst i
      have e := entered s T S ho yes
      rw [need,ite_eq_left rfl]
      omega
    rw [ite_eq_right i0]
    have unc : ∀ r ∈ S, Uncharged RRRLL s r := by
      intro r hr
      refine ⟨hr.2, ?_⟩
      have ne : r ≠ rightRoom s.site s.dir := fun e => ho (e ▸ hr)
      rw [ite_eq_right ne]
      simp [ajarCorners,ajar_zero (zero _)]
    have g := Frontier.internal book RRRLL RRRLL_rule.2.1 RRRLL_rule.2.2.1 s T endL S
      (fun t => completeWall RRRLL s t f axis pos j) ho unc fresh (deepAt f axis pos s T j (by omega)) clear (aheadRoom j (by omega)) yes
    have eq : both RRRLL s T S = volumeAt f pos s T (j+1) := by
      unfold volumeAt both
      congr 1
      ext t
      simp only [mem_filter,S,beyond,h,Set.mem_ofPred_eq,col_roomAt,col_opp,and_true,Nat.cast_add,Nat.cast_one]
      simp only [Int.add_one_le_iff]
    rw [eq] at g
    change 13 * volumeAt f pos s T (j+1) + 35 * entries RRRLL s T S + 9 ≤ 31 * countAt f pos s T j at g
    have ac := extraClock f axis pos s zero T (j+1) i (by omega) (by omega) 0 (Or.inl rfl) front
    have e : (3 * need i + 39 * i + 223) / 54 ≤ entries RRRLL s T S := by
      by_cases first : i = 1
      · subst i
        have start : need 1 = 1 := by decide
        omega
      by_cases pair : Pair RRRLL (run RRRLL s T)
      · have ac' := extraClock f axis pos s zero T (j+1) i (by omega) (by omega) 1
          (Or.inr ⟨rfl,by omega,twin pair⟩) front
        omega
      have g' := improved book testAll RRRLL RRRLL_rule.2.1 RRRLL_rule.2.2.1 s T endL S
        (fun t => completeWall RRRLL s t f axis pos j) ho unc fresh
        (deepAt f axis pos s T j (by omega)) clear (aheadRoom j (by omega)) (detail j (by omega)) pair yes
      rw [eq] at g'
      change 13 * volumeAt f pos s T (j+1) + 35 * entries RRRLL s T S + 15 ≤ 31 * countAt f pos s T j at g'
      omega
    exact (Nat.sub_le_sub_right (Nat.add_le_add prev (Nat.mul_le_mul_left 2 e)) 1).trans (by omega)

/-- First arrival at height 205 needs at least this many moves. -/
theorem first205 {l : ℕ → Option Sharp.Row} (book : Frontier.Verified l)
    (testAll : ∀ {i r}, l i = some r → strong r = true)
    (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool)
    (s : State 5) (zero : ∀ z, s.phase z = 0) (T : ℕ)
    (hd : 205 ≤ height f pos (roomAt RRRLL s 0) (roomAt RRRLL s T))
    (before : ∀ u < T, height f pos (roomAt RRRLL s 0) (roomAt RRRLL s u) < 205) :
    1017124846843 ≤ T := by
  cases T with
  | zero => simp [height] at hd
  | succ t =>
    have away : ∀ u ≤ t, roomAt RRRLL s u ≠ roomAt RRRLL s (t+1) := by
      intro u hu eq
      have b := before u (by omega)
      rw [eq] at b
      omega
    have a : letterAt RRRLL s t = .L := by
      by_contra neg
      apply away t le_rfl
      rw [roomAt_succ,ite_eq_right neg]
    have fr := freshAt RRRLL RRRLL_rule.2.1 s zero t away
    obtain ⟨m, twin, detail, clear, aheadRoom⟩ := mate axis zero before hd a
    have k := lower book testAll f axis pos s zero (t+1) ⟨t,rfl,a⟩ fr clear aheadRoom twin detail m 0 205 (by omega) (by omega)
    have g := extraClock f axis pos s zero (t+1) 0 205 (by omega) (by omega) 0 (Or.inl rfl) m
    have le : volumeAt f pos s (t+1) 0 ≤ t+1 := by
      have lim (S : Set Site) : both RRRLL s (t+1) S ≤ t+1 := by
        unfold both
        exact (card_filter_le _ _).trans (by simp)
      exact lim _
    rw [value] at k
    omega

theorem prefixBound {l : ℕ → Option Sharp.Row} (book : Frontier.Verified l)
    (testAll : ∀ {i r}, l i = some r → strong r = true)
    (s : State 5) (zero : ∀ z, s.phase z = 0)
    (T : ℕ) (hT : T < 1017124846843) : reach RRRLL s T ≤ 204 := by
  apply Finset.sup_le
  intro t ht
  have each (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) :
      (f (roomAt RRRLL s t) - f (roomAt RRRLL s 0)).natAbs ≤ 204 := by
    have lim (pos : Bool) : height f pos (roomAt RRRLL s 0) (roomAt RRRLL s t) < 205 := by
      by_contra! bad
      have existsTime : ∃ v, 205 ≤ height f pos (roomAt RRRLL s 0) (roomAt RRRLL s v) := ⟨t,bad⟩
      have first := first205 book testAll f axis pos s zero (Nat.find existsTime) (Nat.find_spec existsTime)
        (fun u hu => lt_of_not_ge (Nat.find_min existsTime hu))
      have := Nat.find_min' existsTime bad
      have := mem_range.mp ht
      omega
    have a := lim true
    have b := lim false
    simp only [height,Bool.false_eq_true,ite_true,ite_false] at a b
    omega
  exact max_le (each _ (Or.inl rfl)) (each _ (Or.inr rfl))

end WordAnt.Paired
