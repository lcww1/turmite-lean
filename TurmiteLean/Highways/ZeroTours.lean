import TurmiteLean.Highways.AreaClock

namespace TurmiteLean.Highways.ZeroTours
open TurmiteLean.Parity GrowthClock AreaClock
open FourLeftFourRight (word)

noncomputable def tour (t : Nat) := (tour_at t).choose
noncomputable abbrev start (t : Nat) := T (tour t)
noncomputable abbrev finish (t : Nat) := T (tour t)+L (tour t)

theorem bracket (t : Nat) : start t≤t ∧ t<finish t := by
  obtain ⟨n,eqn,less⟩ := (tour_at t).choose_spec
  change T (tour t) ≤ t ∧ t < T (tour t)+L (tour t)
  change t=T (tour t)+n at eqn
  change n<L (tour t) at less
  omega

theorem rank_rises (m : Nat) (pos : 0<m) : H4 m < H4 (m+1) := by
  apply Nat.lt_of_not_ge
  intro h
  have le := mono llrr h
  have old := hit_exact llrr m pos (attainable m).1
  have new := hit_exact llrr (m+1) (by omega) (attainable _).1
  change area llrr (H4 m)=m at old
  change area llrr (H4 (m+1))=m+1 at new
  omega

theorem between_hits (m t : Nat) (lo : H4 m≤t) (hi : t<H4 (m+1)) : area llrr t=m := by
  have past := (hit_spec llrr m (attainable m).1).1
  have future := (hit_spec llrr (m+1) (attainable _).1).2 t hi
  have grows := mono llrr lo
  change m≤area llrr (H4 m) at past
  omega

private theorem represented (i n : Nat) (hn : n≤L i) :
    (itinerary (field i) n).cell=(fast (T i+n)).cell := by
  have inv := prefix_invariant (field i) emptyVisited zeroCounters (circuit i)
    (stageH1 _ blank_blockAligned i) n hn
  exact (congrArg HalfEdge.cell inv.head).symm.trans
    ((both_passes i n hn).1.cell.symm.trans (repeated_trace i n hn).1)

theorem tour_piece (i a b : Nat) (lower : T i≤a) (ordered : a≤b) (upper : b≤T i+L i)
    (D : List Cell) (covers : ∀ t, a≤t → t<b → (fast t).cell∈D) : b-a≤2*D.length := by
  let off := a-T i
  let span := b-a
  let indices := List.range' off span
  let cells := fun k => (itinerary (field i) k).cell
  have sub : indices.Sublist (List.range (L i)) := by
    rw [List.range_eq_range']
    apply List.Sublist.trans _ (List.range'_sublist_right.mpr (show off+span≤L i by dsimp [off,span]; omega))
    have pre := List.sublist_append_right (List.range' 0 off) (List.range' (0+off) span)
    rw [List.range'_append_1] at pre
    simpa only [indices,Nat.zero_add] using pre
  have mem : ∀ c ∈ indices.map cells, c∈D := by
    intro c hc
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hc
    obtain ⟨j,hj,eqn⟩ := List.mem_range'.mp hk
    simp only [Nat.one_mul] at eqn
    dsimp [span] at hj
    dsimp [off] at eqn
    rw [show cells k=(fast (T i+k)).cell from represented i k (by omega)]
    exact covers _ (by omega) (by omega)
  have count : ∀ c, (indices.map cells).countP (fun x => decide (x=c))≤2 := by
    intro c
    rw [List.countP_map]
    have small := List.Sublist.countP_le (p:=fun k => decide (cells k=c)) sub
    have eqn := (circuit i).occurrences_eq_visitCount c
    change (List.range (L i)).countP (fun k => decide (cells k=c)) = _ at eqn
    exact Nat.le_trans small (eqn ▸ visitCount_le_two (field i) c)
  simpa [indices,span] using length_le_two_mul D (indices.map cells) mem count

/-- Full tours strictly between the tour of discovery m and the tour of
discovery m+1. If the two discoveries are in the same tour, this is zero. -/
noncomputable def zeroGap (m : Nat) := start (H4 (m+1))-finish (H4 m)

private theorem after_return (m : Nat) (pos : 0<m) :
    start (H4 (m+1)) < H4 (m+1) := by
  let b := H4 (m+1)
  have lower := (bracket b).1
  have later := rank_rises m pos
  have first := hit4_first (m+1) (by omega)
  change FirstAt llrr (fast b).cell b at first
  by_cases eqn : start b=b
  · have home := (atOrigin_W_returnTime Parity.blank blank_blockAligned (tour b)).1
    change (W Parity.blank (start b)).cell=(0,0) at home
    rw [eqn] at home
    have atOrigin : (fast b).cell=(0,0) := by rw [fast_parity]; exact home
    have initial : (fast 0).cell=(0,0) := rfl
    exact False.elim (first.2 0 (by dsimp [b]; omega) (initial.trans atOrigin.symm))
  · change start b<b; omega

/-- Every physical endpoint in a nonempty middle interval has exactly m cells,
including both of its north-return endpoints. -/
theorem zero_gap_flat (m t : Nat) (pos : 0<m)
    (lo : finish (H4 m) ≤ t) (hi : t ≤ start (H4 (m+1))) : area llrr t=m := by
  exact between_hits m t (by have h := (bracket (H4 m)).2; omega)
    (by have h := after_return m pos; omega)

theorem gap_price (m : Nat) (pos : 0<m) :
    H4 (m+1)-H4 m ≤ zeroGap m+4*m := by
  let a := H4 m
  let b := H4 (m+1)
  have lt : a<b := rank_rises m pos
  let D := sites llrr (b-1)
  have size : D.length=m := between_hits m (b-1) (by change a≤b-1; omega) (by change b-1<b; omega)
  have covers : ∀ t, t<b → (fast t).cell∈D :=
    fun t ht => (mem_sites _ _ _).2 ⟨t,by omega,rfl⟩
  obtain ⟨al,ah⟩ := bracket a
  obtain ⟨bl,bh⟩ := bracket b
  have left := tour_piece (tour a) a (min b (finish a)) al (by omega) (Nat.min_le_right _ _) D
    (fun t _ ht => covers t (by omega))
  have right := tour_piece (tour b) (max a (start b)) b (Nat.le_max_right _ _) (by omega)
    (Nat.le_of_lt bh) D (fun t _ => covers t)
  change b-a ≤ (start b-finish a)+4*m
  omega

/-- Physical work of all complete no-gain tours between discoveries a and a+k. -/
noncomputable def zeroWork (a : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => zeroWork a k + zeroGap (a+k)

theorem zero_le_elapsed (a k : Nat) (pos : 0<a) :
    zeroWork a k + H4 a ≤ H4 (a+k) := by
  induction k with
  | zero => simp [zeroWork]
  | succ k ih =>
    have b := (bracket (H4 (a+k+1))).1
    have e := (bracket (H4 (a+k))).2
    have increase := rank_rises (a+k) (by omega)
    rw [zeroWork,zeroGap]
    change _ ≤ H4 (a+k+1)
    omega

theorem interval_price (a k : Nat) (pos : 0<a) :
    H4 (a+k)-H4 a ≤ zeroWork a k + 4*(a*k)+2*(k*(k-1)) := by
  induction k with
  | zero => simp [zeroWork]
  | succ k ih =>
    have inc := gap_price (a+k) (by omega)
    rw [zeroWork]
    cases k with
    | zero => simp [zeroWork] at *; omega
    | succ k =>
      simp only [Nat.succ_sub_one,Nat.mul_succ,Nat.succ_mul,Nat.add_succ,Nat.add_zero] at *
      omega

theorem quadratic_productive_budget (m : Nat) (pos : 0<m) :
    H4 (2*m)-H4 m ≤ zeroWork m m+6*(m*m) := by
  have price := interval_price m m pos
  rw [show m+m=2*m by omega] at price
  have le := Nat.mul_le_mul_left m (Nat.sub_le m 1)
  omega

theorem transfer_quadratic (m K : Nat) (pos : 0<m)
    (zeroBudget : zeroWork m m ≤ K*(m*m)) :
    H4 (2*m)-H4 m ≤ (K+6)*(m*m) ∧ H8 (2*m)-H8 m ≤ (2*K+14)*(m*m) := by
  have base := quadratic_productive_budget m pos
  have slow := transfer_epoch m pos
  have le : m ≤ m*m := by simpa using Nat.mul_le_mul_left m (show 1≤m by omega)
  simp only [Nat.add_mul,Nat.mul_assoc]
  omega

end TurmiteLean.Highways.ZeroTours
