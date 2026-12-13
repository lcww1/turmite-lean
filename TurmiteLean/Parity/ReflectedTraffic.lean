import TurmiteLean.Parity.OriginMirror
import TurmiteLean.Parity.OriginGeometry

/-! In a discovery gap, the odd laps are complete. A negative pair on
the return row closes on an odd lap, at the mirror of an earlier upper
contact. The exact correction consists of leading orphans. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin

noncomputable def oddHits (σ : SymbolField) (hb : BlockAligned σ) (c : Cell) :
    Nat → Nat → Nat
  | _, 0 => 0
  | a, n+1 => (if (W σ a).cell = c then lapIndex σ hb a % 2 else 0) +
      oddHits σ hb c (a+1) n

private theorem hits_add (σ : SymbolField) (hb : BlockAligned σ) (c : Cell) (a n m : Nat) :
    oddHits σ hb c a (n+m) = oddHits σ hb c a n + oddHits σ hb c (a+n) m := by
  induction n generalizing a with
  | zero => simp [oddHits]
  | succ n ih =>
    rw [Nat.succ_add,oddHits,oddHits,ih]
    simp [Nat.add_assoc,Nat.add_comm 1 n]

private theorem north_unused (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (c : Cell) (line : siteLine c = row) (away : c ≠ gate) (a : Nat) :
    (W σ a).counters ⟨c,.north⟩ = 0 := by
  have col : oddColour c = true := by
    cases h : oddColour c <;> simp [siteLine,h,row] at line ⊢
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [exit_update σ a c .north (by rw [col]; decide),ih,ite_eq_right]
    intro step
    have h := row_exit σ hb hr a (by rw [step.1,line])
    rw [step.1,step.2] at h
    simp [away] at h

/-- Off-gate departures open pairs on even laps and close them on odd laps,
since the unused north edge has counter zero. -/
theorem off_gate_phase (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (c : Cell) (line : siteLine c = row) (away : c ≠ gate) (a : Nat)
    (here : (W σ a).cell = c) :
    ((W σ a).symbols c).val % 2 = lapIndex σ hb a % 2 := by
  have col : oddColour c = true := by
    cases h : oddColour c <;> simp [siteLine,h,row] at line ⊢
  have south := row_exit σ hb hr a (by rw [here,line])
  rw [here] at south
  have ds := south.resolve_right fun h => away h.1
  have t := (clock_in_lap σ hb a).choose_spec
  have par := crossing_parity_at_step σ hb (lapIndex σ hb a) a t.1 t.2
  rw [here,ds] at par
  have e := exit_parity σ hb a c .north (by rw [col]; decide)
  rw [north_unused σ hb hr c line away a,Nat.zero_add] at e
  exact e.symm.trans par

private theorem odd_count (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (c : Cell) (line : siteLine c = row) (away : c ≠ gate) (a n : Nat) :
    oddHits σ hb c a n =
      ((exits c (trace σ a n)).length + ((W σ a).symbols c).val%2)/2 := by
  induction n generalizing a with
  | zero => simp [trace,exits,oddHits]
  | succ n ih =>
    have update : (W σ (a+1)).symbols c =
        if c = (W σ a).cell then (W σ a).symbols c + 1 else (W σ a).symbols c := rfl
    rw [oddHits,ih,update]
    by_cases pos : (W σ a).cell = c
    · have := off_gate_phase σ hb hr c line away a pos
      have tick (s : Symbol) : (s+1).val%2 = (s.val+1)%2 := by revert s; decide
      simp [trace,exits,pos,tick]
      omega
    · simp [trace,exits,pos,Ne.symm pos]

def orphan (start : SymbolField) (c : Cell) (t : List Event) : Nat :=
  if (exits c t).isEmpty then 0 else (start c).val%2

theorem odd_balance (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (c : Cell) (line : siteLine c = row) (away : c ≠ gate) (a n : Nat) :
    let t := trace σ a n
    let start := (W σ a).symbols
    completed (start c) (exits c t) = (orphan start c t : Int) - oddHits σ hb c a n ∧
      orphan start c t ≤ oddHits σ hb c a n := by
  intro t start
  rw [off_gate_score σ hb hr a n c line away t [] (List.append_nil _),
      odd_count σ hb hr c line away]
  have phase : parity (start c) = 0 ↔ (start c).val%2 = 0 :=
    ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
  change -((((exits c t).length - if parity (start c) = 0 then 0 else 1)/2 : Nat) : Int)
      = _ ∧ _
  dsimp only [orphan,t,start] at *
  by_cases h : parity ((W σ a).symbols c) = 0
  · simp [h,phase.mp h]
  · have odd : ((W σ a).symbols c).val%2 = 1 := by
      have := mt phase.mpr h
      omega
    cases exits c (trace σ a n) <;> simp [h,odd] <;> omega


private theorem hits_inside (σ : SymbolField) (hb : BlockAligned σ)
    (c : Cell) (a n i : Nat)
    (lower : returnTime σ hb.finiteRotorSupport i ≤ a)
    (upper : a+n ≤ returnTime σ hb.finiteRotorSupport (i+1)) :
    oddHits σ hb c a n = i%2 * (exits c (trace σ a n)).length := by
  induction n generalizing a with
  | zero => simp [oddHits,exits,trace]
  | succ n ih =>
    let T := returnTime σ hb.finiteRotorSupport
    let j := lapIndex σ hb a
    have clock : T j ≤ a ∧ a < T (j+1) := (clock_in_lap σ hb a).choose_spec
    have mono {x y : Nat} (h : x ≤ y) : T x ≤ T y := by
      rcases Nat.eq_or_lt_of_le h with rfl | lt
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (returnTime_lt_of_lt _ _ lt)
    change T i ≤ a at lower
    change a+(n+1) ≤ T (i+1) at upper
    have here : lapIndex σ hb a = i := by
      change j = i
      rcases Nat.lt_trichotomy j i with l|e|g
      · have := mono (show j+1 ≤ i from l)
        omega
      · exact e
      · have := mono (show i+1 ≤ j from g)
        omega
    have tail := ih (a+1) (by exact Nat.le_trans lower (Nat.le_add_right _ _))
      (by rw [show a+1+n = a+(n+1) by omega]; exact upper)
    by_cases p : (W σ a).cell = c <;>
      simp [oddHits,here,tail,trace,exits,p,Nat.mul_add,Nat.add_comm]

/-- The k complete odd laps between two even laps i and i + 2k. -/
noncomputable def oddLaps (σ : SymbolField) (hb : BlockAligned σ) (i : Nat) :
    Nat → List (List Event)
  | 0 => []
  | k+1 =>
    let T := returnTime σ hb.finiteRotorSupport
    trace σ (T (i+1)) (T (i+2)-T (i+1)) :: oddLaps σ hb (i+2) k

theorem oddLaps_length (σ : SymbolField) (hb : BlockAligned σ) (i k : Nat) :
    (oddLaps σ hb i k).length = k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [oddLaps,ih]

def contacts (c : Cell) (laps : List (List Event)) :=
  (laps.map fun t => (exits (reflectCell c) t).length).sum

/-- Ignore the two even fragments. On each intervening odd lap use
the exact reflected count, even for a multiply visited cell. -/
theorem odd_reflection (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (c : Cell) (i k a b : Nat) (even : i%2 = 0) (ab : a ≤ b)
    (start : lapIndex σ hb a = i) (stop : lapIndex σ hb b = i+2*k) :
    oddHits σ hb c a (b-a) = contacts c (oddLaps σ hb i k) := by
  let T := returnTime σ hb.finiteRotorSupport
  induction k generalizing i a with
  | zero =>
    have ha : T i ≤ a ∧ a < T (i+1) := start ▸ (show T (lapIndex σ hb a) ≤ a ∧
        a < T (lapIndex σ hb a+1) from (clock_in_lap σ hb a).choose_spec)
    have he : lapIndex σ hb b = i := by omega
    have hz : T (lapIndex σ hb b) ≤ b ∧ b < T (lapIndex σ hb b+1) :=
      (clock_in_lap σ hb b).choose_spec
    rw [he] at hz
    rw [hits_inside σ hb c a (b-a) i ha.1 (by rw [Nat.add_sub_of_le ab]; exact Nat.le_of_lt hz.2)]
    simp [even,contacts,oddLaps]
  | succ k ih =>
    have ha : T (lapIndex σ hb a) ≤ a ∧ a < T (lapIndex σ hb a+1) :=
      (clock_in_lap σ hb a).choose_spec
    have hz : T (lapIndex σ hb b) ≤ b ∧ b < T (lapIndex σ hb b+1) :=
      (clock_in_lap σ hb b).choose_spec
    rw [start] at ha
    have middle : T (i+1) < T (i+2) := returnTime_lt_of_lt _ _ (by omega)
    have rest : T (i+2) ≤ b := by
      rcases Nat.eq_or_lt_of_le (show i+2 ≤ lapIndex σ hb b by omega) with e|lt
      · rw [e]; exact hz.1
      · exact Nat.le_trans (Nat.le_of_lt (returnTime_lt_of_lt _ _ lt)) hz.1
    have before := hits_inside σ hb c a (T (i+1)-a) i ha.1 (by
      rw [Nat.add_sub_of_le (Nat.le_of_lt ha.2)]; exact Nat.le_refl _)
    have mid := hits_inside σ hb c (T (i+1)) (T (i+2)-T (i+1)) (i+1) (Nat.le_refl _) (by
      rw [Nat.add_sub_of_le (Nat.le_of_lt middle)]; exact Nat.le_refl _)
    have reflect := mirrored_reads σ hb hr (i+1) 1 c
    have tail := ih (i+2) (T (i+2)) (by omega) rest (lapIndex_at_return σ hb _) (by omega)
    rw [show b-a = (T (i+1)-a) + ((T (i+2)-T (i+1)) + (b-T (i+2))) by omega,
        hits_add, Nat.add_sub_of_le (Nat.le_of_lt ha.2),hits_add,
        Nat.add_sub_of_le (Nat.le_of_lt middle),before,mid,tail]
    change (exits (reflectCell c) (trace σ (T (i+1)) (T (i+2)-T (i+1)))).length =
      (exits c (trace σ (T (i+1)) (T (i+2)-T (i+1)))).length at reflect
    simp only [contacts,oddLaps,List.map_cons,List.sum_cons,even,Nat.zero_mul,Nat.zero_add,
      show (i+1)%2 = 1 by omega,Nat.one_mul]
    rw [← reflect]


/-- At time a the ant departs a fresh site. The interval starts one step
later and ends immediately before the next fresh departure. Only freshness
at the two endpoints is needed. -/
def Fresh (σ : SymbolField) (a : Nat) :=
  (W σ a).visited (W σ a).cell = false

noncomputable def gapLaps (σ : SymbolField) (hb : BlockAligned σ) (a n : Nat) :=
  let i := lapIndex σ hb a
  oddLaps σ hb i ((lapIndex σ hb (a+1+n) - i)/2)

private theorem fresh_even (σ : SymbolField) (hb : BlockAligned σ) (a : Nat) (f : Fresh σ a) :
    lapIndex σ hb a % 2 = 0 := by
  have h := (clock_in_lap σ hb a).choose_spec
  exact discovery_even_lap σ hb _ a h.1 h.2 f

theorem gap_reflection (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) (first : Fresh σ a) (last : Fresh σ (a+1+n)) (c : Cell) :
    oddHits σ hb c (a+1) n = contacts c (gapLaps σ hb a n) := by
  have e := fresh_even σ hb a first
  have z := fresh_even σ hb _ last
  have mono := returns_count σ hb a (1+n)
  rw [← Nat.add_assoc] at mono
  have h := odd_reflection σ hb hr c (lapIndex σ hb a)
    ((lapIndex σ hb (a+1+n) - lapIndex σ hb a)/2) a (a+1+n) e (by omega) rfl (by omega)
  rw [show a+1+n-a = n+1 by omega,oddHits,e] at h
  simpa [gapLaps] using h

def lowerSites (S : List Cell) :=
  (S.erase gate).filter fun c => siteLine c == row

def orphans (start : SymbolField) (S : List Cell) (t : List Event) :=
  ((lowerSites S).map fun c => orphan start c t).sum

def upperCount (S : List Cell) (lap : List Event) :=
  ((lowerSites S).map fun c => (exits (reflectCell c) lap).length).sum

def traffic (S : List Cell) (laps : List (List Event)) := laps.map (upperCount S)

private theorem transpose (cells : List Cell) (laps : List (List Event)) :
    (cells.map fun c => contacts c laps).sum =
    (laps.map fun t => (cells.map fun c => (exits (reflectCell c) t).length).sum).sum := by
  induction laps with
  | nil =>
    induction cells with
    | nil => rfl
    | cons c cs ih => simp [contacts] at ih ⊢; exact ih
  | cons t ts ih =>
    rw [List.map_cons,List.sum_cons,← ih]
    clear ih
    induction cells with
    | nil => rfl
    | cons c cs ih =>
      simp only [List.map_cons,List.sum_cons,contacts] at ih ⊢
      omega

/-- In a discovery gap Q plus the initial orphans equals the total upper
traffic on odd laps. Even the orphan correction uses only touched sites. -/
theorem reflected_debt (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) (first : Fresh σ a) (last : Fresh σ (a+1+n)) (S : List Cell) (nd : S.Nodup) :
    let t := trace σ (a+1) n
    let start := (W σ (a+1)).symbols
    (completedLine start (S.erase gate) row t).natAbs + orphans start S t =
      (traffic S (gapLaps σ hb a n)).sum := by
  intro t start
  let laps := gapLaps σ hb a n
  have aux (cs : List Cell) (valid : ∀ c ∈ cs, siteLine c = row ∧ c ≠ gate) :
      let score := (cs.map fun c => completed (start c) (exits c t)).sum
      score ≤ 0 ∧ score.natAbs + (cs.map fun c => orphan start c t).sum =
        (cs.map fun c => contacts c laps).sum := by
    induction cs with
    | nil => exact ⟨Int.le_refl 0,rfl⟩
    | cons c cs ih =>
      obtain ⟨line,away⟩ := valid c (by simp)
      have single := odd_balance σ hb hr c line away (a+1) n
      rw [gap_reflection σ hb hr a n first last c] at single
      have tail := ih (fun x hx => valid x (by simp [hx]))
      simp only [List.map_cons,List.sum_cons,start,t,laps] at tail single ⊢
      omega
  have good (c : Cell) (h : c ∈ lowerSites S) : siteLine c = row ∧ c ≠ gate := by
    obtain ⟨mem,eq⟩ := List.mem_filter.mp h
    exact ⟨eq_of_beq eq,fun e => nd.not_mem_erase (e ▸ mem)⟩
  exact (aux (lowerSites S) good).2.trans (transpose _ _)

def emptyLaps (xs : List Nat) := xs.count 0
def extra (xs : List Nat) := (xs.map (fun n => n-1)).sum

theorem contact_balance (xs : List Nat) :
    xs.sum + emptyLaps xs = xs.length + extra xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [emptyLaps,extra] at ih ⊢ <;> omega

/-- The exact threshold for the off-gate charge to fit a budget b,
expressed as the excess beyond one contact per odd lap, offset by
empty laps and unmatched first reads. -/
theorem debt_iff (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) (first : Fresh σ a) (last : Fresh σ (a+1+n)) (S : List Cell) (nd : S.Nodup)
    (b : Nat) :
    let t := trace σ (a+1) n
    let start := (W σ (a+1)).symbols
    let xs := traffic S (gapLaps σ hb a n)
    (completedLine start (S.erase gate) row t).natAbs ≤ b ↔
      xs.length + extra xs ≤ b + emptyLaps xs + orphans start S t := by
  intro t start xs
  have h := reflected_debt σ hb hr a n first last S nd
  have j := contact_balance xs
  dsimp only [t,start,xs] at *
  omega

/-- Exclude the discovery of the gate itself. The opening discovery then
cannot complete a return, so exactly half the returns close odd laps. -/
theorem even_window (σ : SymbolField) (hb : BlockAligned σ)
    (a n : Nat) (first : Fresh σ a) (last : Fresh σ (a+1+n))
    (away : (W σ a).cell ≠ gate) (S : List Cell) :
    lapIndex σ hb (a+1+n) - lapIndex σ hb (a+1) =
      2 * (traffic S (gapLaps σ hb a n)).length := by
  have e := fresh_even σ hb a first
  have f := fresh_even σ hb _ last
  have eq := returns_count σ hb a 1
  simp [trace,exits,away] at eq
  simp only [traffic,List.length_map,gapLaps,oddLaps_length]
  omega

/-- Each pair of southward gate departures costs one of the odd-lap
credits. A leading orphan restores one credit, even if the gap starts
or ends inside a lap. -/
theorem debt_iff_discount (σ : SymbolField) (hb : BlockAligned σ) (hr : ReflInvariant σ)
    (a n : Nat) (first : Fresh σ a) (last : Fresh σ (a+1+n)) (away : (W σ a).cell ≠ gate)
    (S : List Cell) (nd : S.Nodup) :
    let t := trace σ (a+1) n
    let start := (W σ (a+1)).symbols
    let xs := traffic S (gapLaps σ hb a n)
    let r := lapIndex σ hb (a+1+n) - lapIndex σ hb (a+1)
    let d := (exits gate t).count .south
    (completedLine start (S.erase gate) row t).natAbs ≤ gateBudget r d ↔
      extra xs + d/2 ≤ emptyLaps xs + orphans start S t := by
  intro t start xs r d
  have h := debt_iff σ hb hr a n first last S nd (gateBudget r d)
  have fresh : r = 2 * xs.length := even_window σ hb a n first last away S
  have paid := return_charge σ hb hr (a+1) n
  have enough : d ≤ r+1 := Nat.le_trans (Nat.le_add_left _ _) paid
  dsimp only [t,start,xs,r,d,gateBudget] at *
  omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges.Origin
