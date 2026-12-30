import EvenDilation.EvenRuns

/-! # Occupation before any move, including between returns -/

namespace TurmiteLean.EvenDilation
open TurmiteLean.Highways

theorem monoTally (P : Position → Prop) (f : Nat → Position) {a b : Nat} (h : a ≤ b) :
    tally P f a ≤ tally P f b := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [tally_add]
  omega

/-- Count the visits to a fixed pose strictly before t (the convention of shares). -/
noncomputable def countPose (p : Position) (w : Nat → State) (t : Nat) :=
  tally (· = p) (fun u => pose (w u)) t

/-- At any time, comparing t to k*t, each fixed pose has count discrepancy at most k-1. -/
theorem countPoseBound {v : Word} {σ : Cell → Nat} (A : Admissible v σ)
    (k : Nat) (hk : 0 < k) (p : Position) (t : Nat) :
    let b := countPose p (ant v σ 1 (by omega)) t
    let d := countPose p (ant v σ k hk) (k*t)
    d ≤ k*b + (k-1) ∧ k*b ≤ d + (k-1) := by
  dsimp only [countPose]
  obtain ⟨i,m,q,hm,hq,ht⟩ := exists_round A 1 (by decide) t
  have hm0 : m = 0 := by omega
  simp only [hm0, Nat.one_mul, Nat.zero_mul, Nat.add_zero] at ht
  subst t
  let P : Position → Prop := (· = p)
  let g := follow (letters v (board v σ i)) home
  let T := returnTime v σ i
  let L := lapLength v σ i
  let F := fun u => pose (ant v σ 1 (by omega) u)
  let D := fun u => pose (ant v σ k hk u)
  have hqL : q ≤ L := Nat.le_of_lt hq
  have full : tally P g L ≤ 1 := by
    unfold P g L lapLength
    rw [tally_follow (A.board i).closed p]
    exact ind_le _
  have pref : tally P g q ≤ 1 := Nat.le_trans (monoTally P g hqL) full
  have hf : tally P F (T+q) = tally P F T + tally P g q := by
    rw [tally_add]
    exact congrArg (tally P F T + ·)
      (tally_congr P q (fun r hr => base_pose A i r (by omega)))
  have hd : ∀ j, j < k → tally P D (k*T+j*L+q) =
      k * tally P F T + j * tally P g L + tally P g q := by
    intro j hj
    rw [tally_add]
    have x : tally P D (k*T+j*L) = tally P D (k*T) + j * tally P g L :=
      tally_round A k hk P i j (by omega)
    have y : tally P D (k*T) = k * tally P F T := shares A k hk P i
    rw [x,y]
    exact congrArg (_ + ·)
      (tally_congr P q (fun r hr => ant_pose A k hk i j r hj (by omega)))
  have spread : k*q = (k-1)*q + q := by
    rw [← Nat.succ_mul, show (k-1).succ = k by omega]
  have sm : (k-1)*q ≤ (k-1)*L := Nat.mul_le_mul_left _ hqL
  have low := monoTally P D (show k*T+0*L+q ≤ k*(T+q) by rw [Nat.mul_add, Nat.zero_mul]; omega)
  have high := monoTally P D (show k*(T+q) ≤ k*T+(k-1)*L+q by rw [Nat.mul_add]; omega)
  rw [hd 0 hk, Nat.zero_mul] at low
  rw [hd (k-1) (by omega)] at high
  have only := Nat.mul_le_mul_left (k-1) full
  rw [Nat.mul_one] at only
  change tally P D (k*(T+q)) ≤ k * tally P F (T+q) + (k-1) ∧
         k * tally P F (T+q) ≤ tally P D (k*(T+q)) + (k-1)
  rw [hf, Nat.mul_add k (tally P F T)]
  rcases (show tally P g q = 0 ∨ tally P g q = 1 by omega) with h|h
  · rw [h, Nat.mul_zero]; omega
  · rw [h, Nat.mul_one]; omega

/-- The same bound for the literal blank walkers in the public statement, both pairing phases. -/
theorem countPoseBlank {u : Word} (hu : EvenRuns u)
    (k : Nat) (hk : 0 < k) (p : Position) (t : Nat) :
    let b := countPose p (orbit u) t
    let d := countPose p (orbit (dilate u k hk)) (k*t)
    d ≤ k*b + (k-1) ∧ k*b ≤ d + (k-1) := by
  obtain ⟨e,_,A,same⟩ := blank_is_ant hu
  have transfer : ∀ j (hj : 0 < j) s, countPose p (orbit (dilate u j hj)) s =
      countPose p (ant (half u hu.1) (fun _ => e) j hj) s :=
    fun j hj s => tally_congr (· = p) s fun r _ => (same j hj r).1
  have one := transfer 1 (by decide) t
  rw [dilate_one] at one
  simp only [one, transfer k hk (k*t)]
  exact countPoseBound A k hk p t

/-- The four distinct pre-move poses used in the corner measurement in §7. -/
noncomputable def countCorner (w : Nat → State) (t : Nat) : Nat :=
  countPose home w t + countPose ((1,0), .east) w t +
  countPose ((1,-1), .south) w t + countPose ((0,-1), .west) w t

/-- Error for the measured four-pose count at a scaled time, including inside a lap. -/
theorem countCornerBlank {u : Word} (hu : EvenRuns u)
    (k : Nat) (hk : 0 < k) (t : Nat) :
    let b := countCorner (orbit u) t
    let d := countCorner (orbit (dilate u k hk)) (k*t)
    d ≤ k*b + 4*(k-1) ∧ k*b ≤ d + 4*(k-1) := by
  have hN := countPoseBlank hu k hk home t
  have hE := countPoseBlank hu k hk ((1,0), .east) t
  have hS := countPoseBlank hu k hk ((1,-1), .south) t
  have hW := countPoseBlank hu k hk ((0,-1), .west) t
  simp only [countCorner, Nat.mul_add]
  omega

end TurmiteLean.EvenDilation
