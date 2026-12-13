import TurmiteLean.Highways.SingleRight.Period

/-!
# Period law for L^(n-2) R L

* `finite_seed` is an unconditional existence theorem for every n ≥ 6.
* `from_blank` is conditional on reaching the stated entrance pattern.
* `balanced_seed` exhibits the exceptional half period at every even n ≥ 6.

The proofs concern physical moves. Leastness quantifies over all later
starts, all displacements and the path alone. No assertion of blank
reachability is built into the definition of the rule.
-/

namespace TurmiteLean.Highways.SingleRight

variable {m n : Nat} {d : Split m} {F : Frame} {s : State}

/-- A valid literal-colour tape supported inside an explicit finite set. -/
def LegalSeed (m : Nat) (s : State) : Prop :=
  (∀ p, s.symbols p < (word m).turns.length) ∧ (∀ p, p ∉ patch → s.symbols p = 0)

theorem legal (d : Split m) : LegalSeed m (seed d) := by
  have ha := d.aa
  have hb := d.bb
  have hc := d.cc
  constructor
  · intro p
    rw [word_length]
    change (if p ∈ patch then paint d p else 0) < _
    split
    · unfold paint
      split <;> (try unfold predColour) <;> (repeat' split) <;> omega
    · omega
  · intro p hp
    simp [seed,hp]

/-- The 42-right-turn translation always holds, including when nonprimitive. -/
theorem period (h : Entry d F s) :
    Events (run m s) (56*(m+2)-52) (twice F.unit) := by
  rw [← period_eq d]
  exact double_events h

theorem least_period (h : Entry d F s) (hne : d ≠ d.flip) :
    Highway (run m s) (56*(m+2)-52) (twice F.unit) := by
  rw [← period_eq d]
  exact unbalanced h hne

theorem half_period (h : Entry d F s) (he : d = d.flip) :
    Highway (run m s) (28*(m+2)-26) F.unit := by
  have eq := period_eq d
  rw [← he] at eq
  rw [show 28*(m+2)-26 = time d by omega]
  exact balanced h he

theorem odd_unbalanced (d : Split m) (odd : (m+2) % 2 = 1) : d ≠ d.flip := by
  intro he
  have ha := d.aa
  have : d.a = d.A := congrArg Split.a he
  omega

/-- Put the entire share of each variable square count in the second block. -/
def extreme (m : Nat) (hm : 4 ≤ m) : Split m :=
  ⟨0,0,0,m,m-2,m-4,by omega,by omega,by omega⟩

/-- Equal shares, available for all even lengths in the family. -/
def equalShares (m : Nat) (hm : 4 ≤ m) (even : m % 2 = 0) : Split m :=
  ⟨m/2,m/2-1,m/2-2,m/2,m/2-1,m/2-2,by omega,by omega,by omega⟩

theorem finite_seed (n : Nat) (hn : 6 ≤ n) :
    (word (n-2)).turns.length = n ∧
    ∃ s, LegalSeed (n-2) s ∧ Highway (run (n-2) s) (56*n-52) (2,2) := by
  let e := extreme (n-2) (by omega)
  have ne : e ≠ e.flip := by
    intro h
    have : 0 = n-2 := congrArg Split.a h
    omega
  have h := least_period (seed_entry e) ne
  rw [show n-2+2 = n by omega] at h
  exact ⟨by rw [word_length]; omega, seed e, legal e, h⟩

theorem balanced_seed (n : Nat) (hn : 6 ≤ n) (even : n % 2 = 0) :
    ∃ s, LegalSeed (n-2) s ∧ Highway (run (n-2) s) (28*n-26) (1,1) := by
  let e := equalShares (n-2) (by omega) (by omega)
  have h := half_period (seed_entry e) rfl
  rw [show n-2+2 = n by omega] at h
  exact ⟨seed e, legal e, h⟩

theorem orbit_tail (m t : Nat) :
    (fun i => orbit (word m) (t+i)) = run m (orbit (word m) t) := by
  funext i
  induction i with
  | zero => rfl
  | succ i ih => rw [← Nat.add_assoc, orbit, run, ih]

/-- A blank orbit needs an actual entrance witness. No claim of first onset. -/
theorem from_blank (n t : Nat) (hn : 6 ≤ n) (d : Split (n-2)) (F : Frame)
    (entry : Entry d F (orbit (word (n-2)) t)) (hne : d ≠ d.flip) :
    Highway (fun i => orbit (word (n-2)) (t+i)) (56*n-52) (twice F.unit) := by
  rw [orbit_tail]
  have h := least_period entry hne
  rwa [show n-2+2 = n by omega] at h

/-- Express an absolute cell in the chosen local frame. -/
def Frame.localCell (F : Frame) (p : Cell) : Cell :=
  let x := p.1 - F.base.1
  let y := p.2 - F.base.2
  match F.north with
  | .north => (x,y)
  | .east => (-y,x)
  | .south => (-x,-y)
  | .west => (y,-x)

theorem Frame.local_place (F : Frame) (p : Cell) : F.localCell (F.place p) = p := by
  cases F with
  | mk b n => cases n <;> simp [localCell, place, Prod.ext_iff] <;> omega

/-- Given a complete finite support cover, inspect only the patch and the
listed cells. The cover may also contain cells that have returned to zero. -/
def checkEntry (d : Split m) (F : Frame) (s : State) (cover : List Cell) : Bool :=
  decide (s.cell = F.place (0,0)) && decide (s.heading = F.dir .west) &&
    (patch ++ cover.map F.localCell).all fun p =>
      decide (Front p → s.symbols (F.place p) = (seed d).symbols p)

theorem checkEntry_iff (d : Split m) (F : Frame) (s : State) (cover : List Cell)
    (complete : ∀ z, z ∉ cover → s.symbols z = 0) :
    checkEntry d F s cover = true ↔ Entry d F s := by
  simp only [checkEntry, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨⟨hc,hh⟩,h⟩
    refine ⟨hc,hh,?_⟩
    intro p hp
    by_cases a : p ∈ patch
    · exact h p (List.mem_append_left _ a) hp
    by_cases b : F.place p ∈ cover
    · have mem : p ∈ cover.map F.localCell :=
        List.mem_map.mpr ⟨_, b, F.local_place p⟩
      exact h p (List.mem_append_right _ mem) hp
    simp [complete _ b, seed, a]
  · intro h
    exact ⟨⟨h.cell,h.heading⟩,fun p _ => h.tape p⟩

/-- A canonical, usually redundant cover for an exact blank replay. -/
def departures (m : Nat) : Nat → List Cell
  | 0 => []
  | t+1 => (orbit (word m) t).cell :: departures m t

theorem departures_cover (m t : Nat) (z : Cell) (h : z ∉ departures m t) :
    (orbit (word m) t).symbols z = 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [departures, List.mem_cons, not_or] at h
    simp only [orbit, step, h.1, ↓reduceIte, ih h.2]

theorem checked_blank (n t : Nat) (hn : 6 ≤ n) (d : Split (n-2)) (F : Frame)
    (ok : checkEntry d F (orbit (word (n-2)) t) (departures (n-2) t) = true)
    (hne : d ≠ d.flip) :
    Highway (fun i => orbit (word (n-2)) (t+i)) (56*n-52) (twice F.unit) :=
  from_blank n t hn d F ((checkEntry_iff _ _ _ _ (departures_cover _ _)).mp ok) hne

/-- The length-12 split at phase 1 of the v1.8.0 trace. -/
def twelve : Split 10 := ⟨0,7,5,10,1,1,rfl,rfl,rfl⟩

theorem twelve_period : Highway (run 10 (seed twelve)) 620 (2,2) :=
  least_period (seed_entry twelve) (fun h => by
    have : (0 : Nat) = 10 := congrArg Split.a h
    contradiction)

end TurmiteLean.Highways.SingleRight
