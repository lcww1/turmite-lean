import Result193
/- Occupation times for blank RRRLL. Liam Welsh, building on Josh Miller's Homing Ants.
Uses the prefix invariant from RoundTrack, the pricing argument in ClockCut and
the straight cut instantiation from RidgeBound. See LICENSE and NOTICE. -/
open Finset
namespace WordAnt.Frontier
open Interior (FullWall fitsFull completeWall)
open Discount
open Sharp RoomBound AtlasBridge.Boundary
set_option autoImplicit false
set_option maxHeartbeats 3000000
variable {n : ℕ} [NeZero n]
open Classical

/-- Keep the open excursion allowance at an arbitrary time, before any record assumptions. -/
theorem prefix36 {l : ℕ → Option Row} (book : Verified l)
    (W : Word n) (he : Even (lefts W n)) (hW : Separate W) (s : State n) (T : ℕ)
    (S : Set Site)
    (boundary : ∀ t, W ((run W s t).phase (run W s t).site) = .L →
      roomAt W s t ∉ S → roomAt W s (t+1) ∈ S →
      ∃ side, FullWall S (run W s (t+1)).site (run W s (t+1)).dir side)
    (out : rightRoom s.site s.dir ∉ S) (hS : ∀ r ∈ S, Uncharged W s r)
    (rounding : ∀ t, roomAt W s t ∉ S →
      13 * both W s t S + 36 * Discount.entries W s t S ≤ 31 * switches W s t S + 1 →
      13 * both W s t S + 36 * Discount.entries W s t S ≤ 31 * switches W s t S)
    : 13 * both W s T S + 36 * Discount.entries W s T S ≤ 31 * switches W s T S +
        92 * (if roomAt W s T ∈ S then 1 else 0) := by
  have time_succ : ∀ t, both W s (t + 1) S = both W s t S +
      if roomAt W s t ∈ S ∧ opp (run W s t).site (roomAt W s t) ∈ S then 1 else 0 := by
    intro t; unfold both; convert card_filter_succ _ t
  have sw : ∀ t, switches W s (t + 1) S = switches W s t S +
      if (roomAt W s t ∈ S ∨ roomAt W s (t + 1) ∈ S) ∧ W ((run W s t).phase (run W s t).site) = .L
      then 1 else 0 := by intro t; unfold switches; rw [sum_range_succ]; rfl
  have en : ∀ t, Discount.entries W s (t + 1) S = Discount.entries W s t S +
      if roomAt W s t ∉ S ∧ roomAt W s (t + 1) ∈ S then 1 else 0 := by
    intro t; unfold Discount.entries; rw [sum_range_succ]
  have main : ∀ t, (roomAt W s t ∈ S → ∃ known y f k m fuel, ∃ c : ℕ, ∃ next,
        At W (run W s t) S known y f k m ∧ test l known fuel k m c next = true ∧
        (AfterL W s t → Fresh W (run W s t) → Deep S (run W s t) → Clear W (run W s t) →
          slot (run W s t).site (run W s t).dir 4 4 ∈ S → 100 ≤ c) ∧
        13 * both W s t S + 36 * Discount.entries W s t S + c ≤ 31 * switches W s t S + 92) ∧
      (roomAt W s t ∉ S → 13 * both W s t S + 36 * Discount.entries W s t S ≤ 31 * switches W s t S) := by
    intro t
    induction t with
    | zero =>
      have r0 : roomAt W s 0 = rightRoom s.site s.dir := rfl
      rw [r0]
      simp [out, both, switches, Discount.entries]
    | succ t ih =>
      have rs : roomAt W s (t + 1) = rightRoom (step W (run W s t)).site (step W (run W s t)).dir := rfl
      have ru : run W s (t + 1) = step W (run W s t) := rfl
      have stay := room_step W (run W s t)
      have fix := rounding (t+1)
      rw [time_succ,sw,en] at fix ⊢
      by_cases inS : roomAt W s t ∈ S
      · obtain ⟨known, y, f, k, m, fuel, c, next, h, hg, -, le⟩ := ih.1 inS
        have hu := uncharged_run W he s _ (hS _ inS) t
        by_cases a : W ((run W s t).phase (run W s t).site) = .L
        · obtain ⟨l1,l2⟩ := left he hW h hu hg a
          simp only [inS, a, ite_true, true_or, true_and, not_true_eq_false, false_and, ite_false] at fix ⊢
          refine ⟨fun yes => ?_, fun no => ?_⟩
          · have hnext : opp (run W s t).site (roomAt W s t) ∈ S := by
              rwa [roomAt_succ, ite_eq_left (show letterAt W s t = .L from a)] at yes
            rw [ite_eq_left hnext]
            obtain ⟨i,r,e,cr,tr⟩ := l2 (rs ▸ yes)
            obtain ⟨g1,g2⟩ := start book.safe e tr (rs ▸ yes)
            refine ⟨_, _, _, _, _, _, r.c, _, ru ▸ g1, g2, fun _ => reserveOK (book.floor e) tr, ?_⟩
            omega
          · have hnext : opp (run W s t).site (roomAt W s t) ∉ S := by
              rwa [roomAt_succ, ite_eq_left (show letterAt W s t = .L from a)] at no
            rw [ite_eq_right hnext] at fix ⊢
            have := l1 (rs ▸ no)
            exact fix no (by omega)
        · obtain ⟨c9, fuel', m', x, g1, g2⟩ := right he hW h hu hg (not_L.mp a)
          have same : roomAt W s (t + 1) = roomAt W s t := by rw [rs, stay, ite_eq_right a]; rfl
          rw [same]
          simp only [inS,a,ite_false,or_self,true_and,not_true_eq_false,false_and]
          refine ⟨fun _ => ⟨_, _, _, _, _, _, c - debit known k, _, ru ▸ g1, g2, ?_, ?_⟩,
            fun no => no.elim⟩
          · rintro ⟨v,eq,l⟩
            have : v = t := by omega
            subst v
            exact absurd l a
          split
          · rename_i hn
            have := debit_ok h hn
            omega
          · omega
      · have le := ih.2 inS
        by_cases a : W ((run W s t).phase (run W s t).site) = .L
        · simp only [inS,a,ite_false,false_or,false_and,not_false_eq_true,true_and,and_true]
          refine ⟨fun yes => ?_, fun no => ?_⟩
          · simp only [yes,ite_true]
            obtain ⟨i,r,e,c,tr⟩ := opening he hW (run W s t) S a book.gates (boundary t a inS yes)
            obtain ⟨g1,g2⟩ := start book.safe e tr (rs ▸ yes)
            refine ⟨_, _, _, _, _, _, r.c, _, ru ▸ g1, g2, fun _ => reserveOK (book.floor e) tr, ?_⟩
            omega
          · simp only [no,ite_false]; omega
        · have same : roomAt W s (t + 1) = roomAt W s t := by rw [rs, stay, ite_eq_right a]; rfl
          rw [same]
          simp only [inS,ite_false,false_or,false_and,and_false]
          exact ⟨fun h => h.elim, fun _ => by omega⟩

  by_cases h : roomAt W s T ∈ S
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, le⟩ := (main T).1 h
    rw [ite_eq_left h]
    omega
  · simpa only [ite_eq_right h,mul_zero,add_zero] using (main T).2 h
end WordAnt.Frontier
namespace WordAnt.Occupation
open Discount Classical RoomBound AtlasBridge.Boundary
open Interior (completeWall)
set_option maxHeartbeats 2000000
theorem priceAll (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool)
    (s : State 5) (zero : ∀ z, s.phase z = 0) (T j : ℕ) :
    5 * countAt f pos s T j ≤ 2 * volumeAt f pos s T j := by
  let h := roomAt RRRLL s 0
  let Q := beyond f pos h j
  have sub : plus Q ⊆ {r | (j : ℤ) ≤ height f pos h r} := by
    rintro r (k | ⟨q,k,a,b⟩)
    · exact le_of_lt k.1
    · have u : (j : ℤ) < height f pos h q := k.1
      change (j : ℤ) ≤ height f pos h r
      rcases axis with rfl|rfl <;> cases pos <;>
        simp only [height,Bool.false_eq_true,ite_true,ite_false] at u ⊢ <;> omega
  have ac := account (u := 31/13) (by norm_num) (by norm_num)
    RRRLL RRRLL_rule.2.1 s zero T Q _ (fun _ hr => hr.2) sub
  rw [theta31,cost_eq] at ac

  unfold countAt volumeAt
  apply Nat.cast_le (α := ℝ) |>.mp
  push_cast
  unfold Q h at ac
  linarith

/-- The endpoint incurs a cost only if it lies strictly beyond this cut. -/
theorem contract (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (pos : Bool)
    (s : State 5) (zero : ∀ z, s.phase z = 0) (T j : ℕ) :
    29 * volumeAt f pos s T (j+1) ≤ 26 * volumeAt f pos s T j +
      370 * (if roomAt RRRLL s T ∈ beyond f pos (roomAt RRRLL s 0) j then 1 else 0) := by
    let h := roomAt RRRLL s 0
    let S := beyond f pos h j
    have ho : rightRoom s.site s.dir ∉ S := homeOut _ _ _ _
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
        13 * both RRRLL s t S + 36 * Discount.entries RRRLL s t S ≤ 31 * switches RRRLL s t S + 1 →
        13 * both RRRLL s t S + 36 * Discount.entries RRRLL s t S ≤ 31 * switches RRRLL s t S := by
      rw [eq]
      exact Stripes.roundDown f axis pos s t j _ o

    have g := Frontier.prefix36 Frontier.verified RRRLL RRRLL_rule.2.1 RRRLL_rule.2.2.1 s T S
      (fun t => completeWall RRRLL s t f axis pos j) ho unc round
    rw [eq] at g
    have bal := balance f axis pos s T j
    have p := priceAll f axis pos s zero T j
    have q := priceAll f axis pos s zero T (j+1)
    unfold countAt at *
    unfold S h at g
    dsimp only at bal
    omega

/-- Combine the two signs along one axis. -/
noncomputable def pair (f : Site → ℤ) (s : State 5) (T j : ℕ) :=
  volumeAt f true s T j + volumeAt f false s T j

theorem start (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd) (s : State 5) (T : ℕ) :
    pair f s T 0 = T := by
  unfold pair
  induction T with
  | zero => simp [volumeAt,both]
  | succ T ih =>
    rw [(Stripes.addBand f axis true s T 0).1, (Stripes.addBand f axis false s T 0).1]
    simp only [Stripes.level,ite_true,Bool.false_eq_true,ite_false]
    split_ifs <;> omega

theorem pairDecay (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd)
    (s : State 5) (zero : ∀ z, s.phase z = 0) (T j : ℕ) :
    (pair f s T j : ℝ) ≤ (26/29 : ℝ)^j * T + 370/3 := by
  induction j with
  | zero => rw [start f axis, pow_zero]; linarith
  | succ j ih =>
    have step : 29 * pair f s T (j+1) ≤ 26 * pair f s T j + 370 := by
      have p := contract f axis true s zero T j
      have q := contract f axis false s zero T j
      simp only [beyond,Set.mem_ofPred_eq,height,col_roomAt,and_true,
        ite_true,Bool.false_eq_true,ite_false] at p q
      unfold pair
      split_ifs at p q <;> omega
    have u : 29 * (pair f s T (j+1) : ℝ) ≤ 26 * pair f s T j + 370 := by exact_mod_cast step
    rw [pow_succ]
    linarith

/-- The other room incident to the same site can be one level nearer home. -/
theorem cover (s : State 5) (T j : ℕ) :
    time RRRLL s T (far (roomAt RRRLL s 0) (j+1)) ≤
      pair Prod.fst s T j + pair Prod.snd s T j := by
  unfold pair
  induction T with
  | zero => simp [time,volumeAt,both]
  | succ T ih =>
    rw [(Stripes.addBand Prod.fst (.inl rfl) true s T j).1,
        (Stripes.addBand Prod.fst (.inl rfl) false s T j).1,
        (Stripes.addBand Prod.snd (.inr rfl) true s T j).1,
        (Stripes.addBand Prod.snd (.inr rfl) false s T j).1]
    have c : Corner (run RRRLL s T).site (roomAt RRRLL s T) := corner_room _ _
    unfold time at ih ⊢
    rw [card_filter_succ]
    by_cases u : roomAt RRRLL s T ∈ far (roomAt RRRLL s 0) (j+1)
    · rw [ite_eq_left u]
      simp only [Set.mem_ofPred_eq,far,distInf,Corner] at c u
      simp only [Stripes.level,ite_true,Bool.false_eq_true,ite_false]
      split_ifs <;> omega
    · rw [ite_eq_right u]
      omega

/-- Count the moves *starting* at distance at least j+1 from the first room. -/
theorem farTime (x : Site) (d : Dir) (T j : ℕ) :
    (time RRRLL (blank 5 x d) T (far (rightRoom x d) (j+1)) : ℝ) ≤
      2 * (26/29 : ℝ)^j * T + 740/3 := by
  let s := blank 5 x d
  have c := cover s T j
  have p := pairDecay Prod.fst (.inl rfl) s (fun _ => rfl) T j
  have q := pairDecay Prod.snd (.inr rfl) s (fun _ => rfl) T j
  change (time RRRLL s T (far (roomAt RRRLL s 0) (j+1)) : ℝ) ≤ _
  exact le_trans (Nat.cast_le.mpr c) (by push_cast; linarith)

theorem pairAtHome (f : Site → ℤ) (axis : f = Prod.fst ∨ f = Prod.snd)
    (s : State 5) (zero : ∀ z, s.phase z = 0) (T j : ℕ)
    (home : roomAt RRRLL s T = roomAt RRRLL s 0) :
    (pair f s T j : ℝ) ≤ (26/29 : ℝ)^j * T := by
  induction j with
  | zero => rw [start f axis, pow_zero, one_mul]
  | succ j ih =>
    have step : 29 * pair f s T (j+1) ≤ 26 * pair f s T j := by
      have p := contract f axis true s zero T j
      have q := contract f axis false s zero T j
      simp only [home,homeOut,ite_false,mul_zero,add_zero] at p q
      unfold pair
      omega
    have u : 29 * (pair f s T (j+1) : ℝ) ≤ 26 * pair f s T j := by exact_mod_cast step
    rw [pow_succ]
    linarith

/-- At home the final excursion is closed for every outward cut. -/
theorem farTimeAtHome (x : Site) (d : Dir) (T j : ℕ)
    (home : roomAt RRRLL (blank 5 x d) T = rightRoom x d) :
    (time RRRLL (blank 5 x d) T (far (rightRoom x d) (j+1)) : ℝ) ≤
      2 * (26/29 : ℝ)^j * T := by
  let s := blank 5 x d
  have c := cover s T j
  have p := pairAtHome Prod.fst (.inl rfl) s (fun _ => rfl) T j home
  have q := pairAtHome Prod.snd (.inr rfl) s (fun _ => rfl) T j home
  change (time RRRLL s T (far (roomAt RRRLL s 0) (j+1)) : ℝ) ≤ _
  exact le_trans (Nat.cast_le.mpr c) (by push_cast; linarith)

theorem trillion (x : Site) (d : Dir) :
    time RRRLL (blank 5 x d) (10^12) (far (rightRoom x d) 50) ≤ 9489037446 ∧
    time RRRLL (blank 5 x d) (10^12) (far (rightRoom x d) 100) ≤ 40363824 ∧
    time RRRLL (blank 5 x d) (10^12) (far (rightRoom x d) 134) ≤ 985508 := by
  refine ⟨?_,?_,?_⟩
  · have h := farTime x d (10^12) 49
    have lt : (time RRRLL (blank 5 x d) (10^12) (far (rightRoom x d) 50) : ℝ) < 9489037447 :=
      lt_of_le_of_lt h (by norm_num)
    have u : time RRRLL (blank 5 x d) (10^12) (far (rightRoom x d) 50) < 9489037447 := by exact_mod_cast lt
    omega
  · have h := farTime x d (10^12) 99
    have lt : (time RRRLL (blank 5 x d) (10^12) (far (rightRoom x d) 100) : ℝ) < 40363825 :=
      lt_of_le_of_lt h (by norm_num)
    have u : time RRRLL (blank 5 x d) (10^12) (far (rightRoom x d) 100) < 40363825 := by exact_mod_cast lt
    omega
  · have h := farTime x d (10^12) 133
    have lt : (time RRRLL (blank 5 x d) (10^12) (far (rightRoom x d) 134) : ℝ) < 985509 :=
      lt_of_le_of_lt h (by norm_num)
    have u : time RRRLL (blank 5 x d) (10^12) (far (rightRoom x d) 134) < 985509 := by exact_mod_cast lt
    omega
end WordAnt.Occupation

#print axioms WordAnt.Occupation.farTime
#print axioms WordAnt.Occupation.farTimeAtHome
#print axioms WordAnt.Occupation.trillion
