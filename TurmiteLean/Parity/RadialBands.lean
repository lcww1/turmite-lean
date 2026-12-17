import TurmiteLean.Parity.RadialReturn

/-! A return and a second launch force two crossings of every
intervening shell cut, on different physical edges. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial

def level (c : Cell) := (radius c).toNat
def layer (S : List Cell) (r : Nat) :=
  (S.filter fun c => level c == r).length

private theorem distance_step (σ : SymbolField) (i : Nat) :
    level (W σ (i+1)).cell ≤ level (W σ i).cell + 1 ∧
    level (W σ i).cell ≤ level (W σ (i+1)).cell + 1 := by
  have step : (W σ (i+1)).cell = neighbour (W σ i).cell (exitSide (W σ i)) := rfl
  rw [step]
  cases exitSide (W σ i) <;> simp [level,radius,neighbour] <;> omega

private theorem up (σ : SymbolField) (i j r : Nat) (le : i ≤ j)
    (lo : level (W σ i).cell ≤ r) (hi : r < level (W σ j).cell) :
    ∃ k, i ≤ k ∧ k < j ∧ level (W σ k).cell = r ∧ level (W σ (k+1)).cell = r+1 := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; omega
  | succ j ih =>
    have lt : i ≤ j := by
      by_cases h : i = j+1
      · subst i; omega
      · omega
    by_cases h : r < level (W σ j).cell
    · obtain ⟨k,a,b,m⟩ := ih lt h
      exact ⟨k,a,by omega,m⟩
    have := distance_step σ j
    exact ⟨j,lt,by omega,by omega,by omega⟩

private theorem down (σ : SymbolField) (i j r : Nat) (le : i ≤ j)
    (hi : r < level (W σ i).cell) (lo : level (W σ j).cell ≤ r) :
    ∃ k, i ≤ k ∧ k < j ∧ level (W σ k).cell = r+1 ∧ level (W σ (k+1)).cell = r := by
  induction j with
  | zero => have : i = 0 := by omega
            subst i; omega
  | succ j ih =>
    have lt : i ≤ j := by
      by_cases h : i = j+1
      · subst i; omega
      · omega
    by_cases h : level (W σ j).cell ≤ r
    · obtain ⟨k,a,b,m⟩ := ih lt h
      exact ⟨k,a,by omega,m⟩
    have := distance_step σ j
    exact ⟨j,lt,by omega,by omega,by omega⟩

theorem no_reverse (σ : SymbolField) (i j : Nat)
    (same : (W σ (i+1)).cell = (W σ j).cell) :
    (W σ i).cell ≠ (W σ (j+1)).cell := by
  intro eq
  have inj (x : Cell) (p q : Side) (h : neighbour x p = neighbour x q) : p = q := by
    cases p <;> cases q <;> simp [neighbour] at * <;> omega
  have u := W_pred_cell σ i
  rw [same,eq] at u
  have dir := inj (W σ j).cell (exitSide (W σ j)) (W σ (i+1)).heading.opposite u
  have hin : entryB (oddColour (W σ (i+1)).cell) (W σ (i+1)).heading.opposite = true :=
    arrival_W σ _
  rw [same,← dir] at hin
  have axis (b : Bool) (r : Rotor) (d : Side) :
      entryB b d.opposite = true → entryB b (turn r d) = false := by
    cases b <;> cases r <;> cases d <;> decide
  have out : entryB (oddColour (W σ j).cell) (exitSide (W σ j)) = false :=
    axis _ _ _ (arrival_W σ j)
  rw [out] at hin
  contradiction

variable {σ : SymbolField} {a n u g v : Nat} {e : Event}

private theorem Trip.mem (trip : Trip σ a n e u g v) (k : Nat) (lo : u ≤ k) (hi : k ≤ v) :
    (W σ k).cell ∈ touched (trace σ a n) := by
  have inside (j : Nat) (h : a ≤ j) (lt : j < a+n) :
      (W σ j).cell ∈ touched (trace σ a n) := by
    apply Peak.ReturnBias.Record.Level.Survival.Older.Access.positive_touched
    exact departureCount_pos σ a n _ (j-a) (by omega) (by rw [Nat.add_sub_of_le h])
  have := trip.start
  have := trip.stop
  have := trip.strict
  by_cases last : k = v
  · rw [last,trip.last,← trip.first]
    exact inside u (by omega) (by omega)
  · exact inside k (by omega) (by omega)

private theorem two {S : List Cell} {x y : Cell} {r : Nat}
    (a : x ∈ S) (b : y ∈ S) (l : level x = r) (m : level y = r) :
    1 ≤ layer S r ∧ (x ≠ y → 2 ≤ layer S r) := by
  have xmem : x ∈ S.filter (fun c => level c == r) := List.mem_filter.mpr ⟨a,by simp [l]⟩
  have ymem : y ∈ S.filter (fun c => level c == r) := List.mem_filter.mpr ⟨b,by simp [m]⟩
  refine ⟨List.length_pos_of_mem xmem,fun ne => ?_⟩
  have nd : [x,y].Nodup := by simp [ne]
  apply nd.length_le_of_subset
  intro z hz
  simp at hz
  rcases hz with rfl|rfl
  · exact xmem
  · exact ymem

/-- At least three distinct departure sites in every adjacent pair
of layers below the charged landing, including the pair at the top. -/
theorem Trip.bands (trip : Trip σ a n e u g v) (r : Nat) (below : r < landing e) :
    let S := touched (trace σ a n)
    1 ≤ layer S r ∧ 1 ≤ layer S (r+1) ∧ 3 ≤ layer S r + layer S (r+1) := by
  intro S
  have atGate : level (W σ g).cell ≤ r := by rw [trip.back]; exact Nat.zero_le _
  have first : r < level (W σ u).cell := by rw [trip.first]; exact below
  have last : r < level (W σ v).cell := by rw [trip.last]; exact below
  obtain ⟨i,ui,ig,bi,ci⟩ := down σ u g r trip.before first atGate
  obtain ⟨j,gj,jv,bj,cj⟩ := up σ g v r trip.after atGate last
  have lo := two (trip.mem (i+1) (by omega) (by omega)) (trip.mem j (by omega) (by omega)) ci bj
  have hi := two (trip.mem i (by omega) (by omega)) (trip.mem (j+1) (by omega) (by omega)) bi cj
  refine ⟨lo.1,hi.1,?_⟩
  by_cases same : (W σ (i+1)).cell = (W σ j).cell
  · exact Nat.add_le_add lo.1 (hi.2 (no_reverse σ i j same))
  · exact Nat.add_le_add (lo.2 same) hi.1

theorem layer_split (S : List Cell) (r : Nat) :
    above level r S = layer S r + above level (r+1) S := by
  induction S with
  | nil => rfl
  | cons x S ih =>
    simp only [layer,above,List.filter_cons,decide_eq_true_eq,beq_iff_eq] at ih ⊢
    split <;> split <;> split <;> (try simp only [List.length_cons]) <;> omega

/-- Sum without double counting. Two adjacent levels cost at least
three cells. The last unpaired level, if present, costs at least one. -/
theorem Trip.spread (trip : Trip σ a n e u g v) :
    3 * landing e + 2 ≤ 2 * (touched (trace σ a n)).length := by
  let S := touched (trace σ a n)
  have first : 1 ≤ layer S 0 :=
    (two (trip.mem g trip.before trip.after) (trip.mem g trip.before trip.after)
      (show level (W σ g).cell = 0 by rw [trip.back]; rfl)
      (show level (W σ g).cell = 0 by rw [trip.back]; rfl)).1
  have mass (r : Nat) (le : r ≤ landing e) :
      3*r + 1 + layer S r ≤ 2*(S.length - above level (r+1) S) := by
    induction r with
    | zero =>
      have eq : above level 0 S = S.length := by simp [above]
      have := layer_split S 0
      omega
    | succ r ih =>
      have p := ih (by omega)
      have q : 3 ≤ layer S r + layer S (r+1) := (trip.bands r le).2.2
      have := layer_split S (r+1)
      omega
  have last : 1 ≤ layer S (landing e) :=
    (two (trip.mem v (by have := trip.strict; omega) (by omega))
      (trip.mem v (by have := trip.strict; omega) (by omega))
      (show level (W σ v).cell = landing e by rw [trip.last]; rfl)
      (show level (W σ v).cell = landing e by rw [trip.last]; rfl)).1
  have := mass (landing e) (by omega)
  change _ ≤ 2*S.length
  omega

/-- If the 64-site budget fails, every charged landing must lie
inside this smaller ball. This holds at every clock. -/
theorem confined (hb : BlockAligned σ) (a n : Nat) (ks : List LineKey) :
    let t := trace σ a n
    let S := touched t
    let start := (W σ a).symbols
    S.length < 64 * outside start S ks t →
    ∀ e ∈ chargedEvents start S ks t, 3 * landing e + 2 < 128 * outside start S ks t := by
  intro t S start bad e he
  obtain ⟨u,g,v,trip⟩ := round_trip hb he
  have h : 3 * landing e + 2 ≤ 2 * S.length := trip.spread
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin.Distance.Excursion.Radial
