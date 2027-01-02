import ReserveTile

/- Use the 336 two-line estimate at depth two and carry it through the 194 proof recurrence. -/
open Finset AtlasBridge.Boundary
namespace WordAnt.Ridge
open Interior (FullWall fitsFull completeWall)
open Discount
open Horizon (entered extraClock mate)
open Frontier (Clear)
open Sharp (slot)
open RoomBound
open Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000

/-- A count floor and its companion weighted floor are updated together.
The quotient targets pairs of entries. The actual entry count may be
one below the even target, in which case the extra read covers the gap. -/
def need : ℕ → ℕ
  | 0 => 0
  | i+1 => need i + 4 * ((3 * need i + 71 * i + (if i = 0 then 104 else if i = 1 then 227 else 357)) / 104) - 3

def deadline (d : ℕ) : ℕ := (5 * need d + 3 * d + 7) / 2

variable {D : ℕ}

theorem lower {l : ℕ → Option Sharp.Row} (book : Frontier.Verified l)
    (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool)
    (s : State 5) (zero : ∀ z, s.phase z = 0) (T : ℕ)
    (endL : AfterL RRRLL s T) (fresh : Fresh RRRLL (run RRRLL s T)) (clear : Clear RRRLL (run RRRLL s T))
    (aheadRoom : ∀ v : ℕ, v < (D + 2) → slot (run RRRLL s T).site (run RRRLL s T).dir 4 4 ∈ beyond f pos (roomAt RRRLL s 0) v)
    (front : ∃ y, Horizon.Edge D f pos (roomAt RRRLL s 0) y ∧ visits RRRLL s T y = 3)
    (joint : 1 ≤ D → 336 + 62 * countAt f pos s T D ≤ 26 * volumeAt f pos s T D)
    (j i : ℕ) (rangeLimit : j+i = (D + 2))
    (hd : (j : ℤ)+i ≤ height f pos (roomAt RRRLL s 0) (roomAt RRRLL s T)) :
    need i ≤ countAt f pos s T j ∧
    (1 ≤ j → 1 ≤ i → 3 * need i + 71 * i + (if i = 1 then 46 else 176) + 62 * countAt f pos s T j ≤
      26 * volumeAt f pos s T j) := by
  induction i generalizing j with
  | zero => exact ⟨Nat.zero_le _,fun _ bad => by omega⟩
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
    by_cases i0 : i = 0
    · subst i
      have e := entered s T S ho yes
      have top := extraClock f axis pos s zero T j 1 hd (by omega) front
      rw [show need 1 = 1 by decide]
      constructor
      · omega
      · intro _ _; rw [ite_eq_left (by rfl)]; omega
    have unc : ∀ r ∈ S, Uncharged RRRLL s r := by
      intro r hr
      refine ⟨hr.2, ?_⟩
      have ne : r ≠ rightRoom s.site s.dir := fun e => ho (e ▸ hr)
      rw [ite_eq_right ne]
      simp [ajarCorners,ajar_zero (zero _)]
    have eq (T : ℕ) : both RRRLL s T S = volumeAt f pos s T (j+1) := by
      unfold volumeAt both
      congr 1
      ext t
      simp only [mem_filter,S,beyond,h,Set.mem_ofPred_eq,col_roomAt,col_opp,and_true,Nat.cast_add,Nat.cast_one]
      simp only [Int.add_one_le_iff]
    have round (t : ℕ) (o : roomAt RRRLL s t ∉ S) :
        13 * both RRRLL s t S + 36 * entries RRRLL s t S ≤ 31 * switches RRRLL s t S + 1 →
        13 * both RRRLL s t S + 36 * entries RRRLL s t S ≤ 31 * switches RRRLL s t S := by
      rw [eq]
      exact Stripes.roundDown f axis pos s t j _ o
    have g := Frontier.internal36 book RRRLL RRRLL_rule.2.1 RRRLL_rule.2.2.1 s T endL S
      (fun t => completeWall RRRLL s t f axis pos j) ho unc fresh (deepAt f axis pos s T j (by omega)) clear (aheadRoom j (by omega)) round yes
    rw [eq] at g
    change 13 * volumeAt f pos s T (j+1) + 36 * entries RRRLL s T S + 8 ≤ 31 * countAt f pos s T j at g
    have carried := prev.2 (by omega) (by omega)
    let k := (3 * need i + 71 * i + (if i = 1 then 227 else 357)) / 104
    have admission : 2*k ≤ entries RRRLL s T S + 1 := by unfold k; split_ifs at * <;> omega
    have growth : need (i+1) = need i + 4*k - 3 := by
      rw [need,ite_eq_right i0]
    have positive : 0 < k := by unfold k; split_ifs at * <;> omega
    constructor
    · omega
    · intro hj _
      rw [ite_eq_right (show i+1 ≠ 1 by omega)]
      by_cases second : i = 1
      · subst i
        have hD : j = D := by omega
        subst j
        rw [show need (1+1) = 6 by decide]
        exact joint hj
      rw [ite_eq_right second] at carried
      have reads := Stripes.evenLineCost f axis pos s zero T j hj (by omega)
      change volumeAt f pos s T (j+1) + 5 * entries RRRLL s T S +
        entries RRRLL s T S % 2 ≤ volumeAt f pos s T j at reads
      have pay : 2*k ≤ entries RRRLL s T S + entries RRRLL s T S % 2 := by omega
      omega

/-- First arrival at any signed room height D+2. -/
theorem first {l : ℕ → Option Sharp.Row} (book : Frontier.Verified l)
    (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool)
    (s : State 5) (zero : ∀ z, s.phase z = 0) (T : ℕ)
    (hd : (D + 2) ≤ height f pos (roomAt RRRLL s 0) (roomAt RRRLL s T))
    (before : ∀ u < T, height f pos (roomAt RRRLL s 0) (roomAt RRRLL s u) < (D + 2)) :
    deadline (D+2) ≤ T := by
  cases T with
  | zero => simp [height] at hd; omega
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
    obtain ⟨m, clear, aheadRoom⟩ := mate axis zero before hd a
    have joint := twoLines (makeFrame axis zero before hd a)
    have k := lower book f axis pos s zero (t+1) ⟨t,rfl,a⟩ fr clear aheadRoom m joint 0 (D + 2) (by omega) (by omega)
    have g := extraClock f axis pos s zero (t+1) 0 (D + 2) (by omega) (by omega) m
    have le : volumeAt f pos s (t+1) 0 ≤ t+1 := by
      have lim (S : Set Site) : both RRRLL s (t+1) S ≤ t+1 := by
        unfold both
        exact (card_filter_le _ _).trans (by simp)
      exact lim _
    unfold deadline
    omega

theorem prefixBound (D : ℕ) {l : ℕ → Option Sharp.Row} (book : Frontier.Verified l)
    (s : State 5) (zero : ∀ z, s.phase z = 0)
    (T : ℕ) (hT : T < deadline (D+2)) : reach RRRLL s T ≤ (D + 1) := by
  apply Finset.sup_le
  intro t ht
  have each (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) :
      (f (roomAt RRRLL s t) - f (roomAt RRRLL s 0)).natAbs ≤ (D + 1) := by
    have lim (pos : Bool) : height f pos (roomAt RRRLL s 0) (roomAt RRRLL s t) < (D + 2) := by
      by_contra! bad
      have existsTime : ∃ v, (D + 2) ≤ height f pos (roomAt RRRLL s 0) (roomAt RRRLL s v) := ⟨t,bad⟩
      have first := first (D := D) book f axis pos s zero (Nat.find existsTime) (Nat.find_spec existsTime)
        (fun u hu => lt_of_not_ge (Nat.find_min existsTime hu))
      have := Nat.find_min' existsTime bad
      have := mem_range.mp ht
      omega
    have a := lim true
    have b := lim false
    simp only [height,Bool.false_eq_true,ite_true,ite_false] at a b
    omega
  exact max_le (each _ (Or.inl rfl)) (each _ (Or.inr rfl))

end WordAnt.Ridge
