import TurmiteLean.Parity.SupplierTraffic
import TurmiteLean.Parity.OriginMirror

/-! A heavy square at the origin from the return count alone. Use
only complete laps for reflection, losing at most two reads at each end. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread

private theorem origin_step (σ : SymbolField) (t : Nat) (pos : (W σ t).cell = (0,0)) :
    (W σ (t+1)).cell = (1,0) ∨ (W σ (t+1)).cell = (-1,0) := by
  have arr := arrival_W σ t
  unfold Arrival at arr
  rw [pos] at arr
  rw [W_succ_cell,pos]
  unfold exitSide
  generalize rotorOf ((W σ t).symbols (W σ t).cell) = r
  cases r <;> cases h : (W σ t).heading <;> first | left; rfl | right; rfl | rw [h] at arr; contradiction

private theorem horizontal (σ : SymbolField) (a n : Nat) :
    departureCount σ a n (0,0) ≤
      departureCount σ a n (1,0) + departureCount σ a n (-1,0) + 1 := by
  have count : departureCount σ a n (0,0) ≤
      departureCount σ a (n+1) (1,0) + departureCount σ a (n+1) (-1,0) := by
    induction n with
    | zero => rw [departureCount_zero]; omega
    | succ n ih =>
      have step (z : Cell) : departureCount σ a (n+1) z ≤ departureCount σ a (n+1+1) z := by
        rw [departureCount_add σ a (n+1) 1 z]; omega
      by_cases pos : (W σ (a+n)).cell = (0,0)
      · rw [departureCount_succ_of_eq σ a n _ pos]
        have next := origin_step σ (a+n) pos
        rw [Nat.add_assoc] at next
        rcases next with east|west
        · rw [departureCount_succ_of_eq σ a (n+1) _ east]
          have := step (-1,0)
          omega
        · rw [departureCount_succ_of_eq σ a (n+1) _ west]
          have := step (1,0)
          omega
      · rw [departureCount_succ_of_ne σ a n _ pos]
        have := step (1,0)
        have := step (-1,0)
        omega
  simp only [departureCount,countP_range_succ,decide_eq_true_eq] at count ⊢
  split at count <;> split at count <;> first | omega | grind

private theorem middle (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat)
    (high : 70 ≤ departureCount σ a n (0,0)) :
    let T := returnTime σ hb.finiteRotorSupport
    ∃ i k, a ≤ T i ∧ T i ≤ T (i+k) ∧ T (i+k) ≤ a+n ∧
      66 ≤ departureCount σ (T i) (T (i+k)-T i) (0,0) := by
  intro T
  obtain ⟨l,lo,hi⟩ := clock_in_lap σ hb a
  obtain ⟨r,rl,rh⟩ := clock_in_lap σ hb (a+n)
  change T l ≤ a at lo
  change a < T (l+1) at hi
  change T r ≤ a+n at rl
  change a+n < T (r+1) at rh
  have next : T (l+1) < a+n := by
    apply Nat.lt_of_not_ge
    intro no
    have := piece_count σ hb a n l ⟨lo,no⟩ (0,0)
    omega
  have idx : l+1 ≤ r := by
    apply Nat.le_of_not_lt
    intro lt
    rcases Nat.eq_or_lt_of_le (show r+1 ≤ l+1 by omega) with eq|less
    · rw [eq] at rh; omega
    have : T (r+1) < T (l+1) := returnTime_lt_of_lt _ _ less
    omega
  have times : T (l+1) ≤ T r := by
    rcases Nat.eq_or_lt_of_le idx with eq|lt
    · rw [eq]; exact Nat.le_refl _
    exact Nat.le_of_lt (returnTime_lt_of_lt _ _ lt)
  refine ⟨l+1,r-(l+1),by omega,?_⟩
  rw [Nat.add_sub_of_le idx]
  refine ⟨times,rl,?_⟩
  have first := piece_count σ hb a (T (l+1)-a) l ⟨lo,by change _ ≤ T _; omega⟩ (0,0)
  have last := piece_count σ hb (T r) (a+n-T r) r ⟨Nat.le_refl _,by change _ ≤ T _; omega⟩ (0,0)
  have left := departureCount_add σ a (T (l+1)-a) (a+n-T (l+1)) (0,0)
  have right := departureCount_add σ (T (l+1)) (T r-T (l+1)) (a+n-T r) (0,0)
  rw [show T (l+1)-a+(a+n-T (l+1)) = n by omega,Nat.add_sub_of_le (Nat.le_of_lt hi)] at left
  rw [show T r-T (l+1)+(a+n-T r) = a+n-T (l+1) by omega,Nat.add_sub_of_le times] at right
  omega

/-- The direction of the horizontal neighbour is not fixed. The two
rows, on opposite sides of the mirror, lie in the origin component. -/
theorem origin_square (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) (high : 70 ≤ departureCount σ a n (0,0)) :
    let N := departureCount σ a n
    ∃ p : Int, Core N (p,0) ∧ Core N (p+1,0) ∧ Core N (p,-1) ∧ Core N (p+1,-1) := by
  intro N
  let T := returnTime σ hb.finiteRotorSupport
  obtain ⟨i,k,left,order,right,many⟩ := middle σ hb a n high
  let M := departureCount σ (T i) (T (i+k)-T i)
  have mirror (x : Cell) : M (reflectCell x) = M x := by
    have eq := mirrored_reads σ hb hr i k x
    simpa only [trace_count] using eq
  have le (x : Cell) : M x ≤ N x := by
    change a ≤ T i at left
    change T i ≤ T (i+k) at order
    change T (i+k) ≤ a+n at right
    have cut := departureCount_add σ a (T i-a) (a+n-T i) x
    rw [show T i-a+(a+n-T i)=n by omega,Nat.add_sub_of_le left] at cut
    have endCut := departureCount_add σ (T i) (T (i+k)-T i) (a+n-T (i+k)) x
    rw [show T (i+k)-T i+(a+n-T (i+k)) = a+n-T i by omega] at endCut
    unfold M N
    omega
  have center : Core N (0,0) := .root (by unfold N; omega)
  change 66 ≤ M (0,0) at many
  have low (x : Int) : M (x,0) ≤ N (x,-1) := by
    rw [← mirror (x,0)]
    exact le _
  have below : Core N (0,-1) := .step center ⟨.south,rfl⟩ (Nat.lt_of_lt_of_le (by omega) (low 0))
  have horiz : M (0,0) ≤ M (1,0) + M (-1,0) + 1 := horizontal _ _ _
  by_cases east : 32 < M (1,0)
  · exact ⟨0,center,.step center ⟨.east,rfl⟩ (Nat.lt_of_lt_of_le east (le _)),below,
      .step below ⟨.east,rfl⟩ (Nat.lt_of_lt_of_le east (low 1))⟩
  · have west : 32 < M (-1,0) := by omega
    exact ⟨-1,.step center ⟨.west,rfl⟩ (Nat.lt_of_lt_of_le west (le _)),center,
      .step below ⟨.west,rfl⟩ (Nat.lt_of_lt_of_le west (low (-1))),below⟩

private theorem stay {N : Cell → Nat} {s t : Side} {x z : Cell} {j : Nat}
    (route : Route N s t x z j) (P : Cell → Prop)
    (closed : ∀ y, P y → P (neighbour y s) ∧ P (neighbour y t)) (start : P x) : P z := by
  induction route with
  | stop => exact start
  | step _ _ ih =>
    apply ih
    unfold advance
    split
    · exact (closed _ start).1
    · exact (closed _ start).2

private theorem escape_in (σ : SymbolField) (a n : Nat) (s t : Side)
    (ne : s ≠ t) (adj : s ≠ t.opposite) (x : Cell) (core : Core (departureCount σ a n) x)
    (P : Cell → Prop) (start : P x)
    (closed : ∀ y, P y → P (neighbour y s) ∧ P (neighbour y t)) :
    ∃ z ∈ ring σ a n false, P z := by
  classical
  have high : 32 < departureCount σ a n x := by cases core <;> assumption
  obtain ⟨z,j,path,lit,lo,_⟩ := escape σ a n s t ne adj x high
  obtain ⟨_,lim,edge⟩ := route_rim _ _ _ _ _ _ path lo core
  have hit : Boundary (departureCount σ a n) z := ⟨by omega,lim,edge⟩
  exact ⟨z,List.mem_filter.mpr ⟨lit,by simpa using hit⟩,stay path P closed start⟩

/-- Four disjoint quadrant routes. Unlike opposite routes from just
one starting point, adjacent routes here cannot merge. -/
theorem four_sites (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) (high : 70 ≤ departureCount σ a n (0,0)) :
    4 ≤ (ring σ a n false).length := by
  obtain ⟨p,nw,ne,sw,se⟩ := origin_square σ hb hr a n high
  obtain ⟨w,hw,a₁,b₁⟩ := escape_in σ a n .west .north (by decide) (by decide) _ nw
    (fun z => z.1 ≤ p ∧ 0 ≤ z.2) (by simp) (by intro y; simp [neighbour]; omega)
  obtain ⟨x,hx,a₂,b₂⟩ := escape_in σ a n .east .north (by decide) (by decide) _ ne
    (fun z => p < z.1 ∧ 0 ≤ z.2) (by simp; omega) (by intro y; simp [neighbour]; omega)
  obtain ⟨y,hy,a₃,b₃⟩ := escape_in σ a n .west .south (by decide) (by decide) _ sw
    (fun z => z.1 ≤ p ∧ z.2 < 0) (by simp) (by intro y; simp [neighbour]; omega)
  obtain ⟨z,hz,a₄,b₄⟩ := escape_in σ a n .east .south (by decide) (by decide) _ se
    (fun z => p < z.1 ∧ z.2 < 0) (by simp; omega) (by intro y; simp [neighbour]; omega)
  have clean : [w,x,y,z].Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil]
    grind
  exact clean.length_le_of_subset (by
    intro u mem
    simp only [List.mem_cons,List.not_mem_nil] at mem
    rcases mem with rfl|rfl|rfl|rfl|h <;> first | assumption | contradiction)

/-- No supplier selection or observed boundary counts are needed in
this range. The statement is uniform in the interval and allowance. -/
theorem small_demand (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n H U : Nat) (high : 70 ≤ departureCount σ a n (0,0)) (small : H ≤ 2) :
    H*H ≤ max U ((ring σ a n false).length + (ring σ a n true).length) := by
  have := four_sites σ hb hr a n high
  have sq := Nat.mul_le_mul small small
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Peak.ReturnBias.Record.Level.Survival.Older.Access.Ring.Spread
