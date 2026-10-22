import TurmiteLean.Parity.MirrorRecognition

/-!
# A deterministic finite partition of the schedule positions into mirror orbits, and its indexing

From the recorded request data alone — the entries and saved closed paths of a request list — this module
builds stable representatives by FIRST schedule position and a map from every position to a compressed
coordinate; no oracle is read and no actual history enters a definition.

* `relatedPos sched a b`: positions a and b are in range and their requests are `OrbitRelated` (equal, or the
  mirror test in either direction). Reflexive and symmetric unconditionally.
* `rep sched a`: the representative of position a — a itself if no earlier position is related to it, else
  the representative of the FIRST earlier related position (`firstBelow`, a generic least-index search;
  `repFuel` implements the recursion structurally). Unconditionally `rep sched a ≤ a` (`rep_le`) and
  representatives are their own representatives (`rep_idem`); `rep_of_some` / `rep_of_none` unfold it.
* `reps sched`: the positions that are their own representatives, in increasing order (a filter of
  `List.range`, strictly increasing — `reps_strictMono`); `cdim sched = (reps sched).length` is the
  compressed dimension, at most the schedule length (`cdim_le`), zero on the empty schedule (`cdim_nil`).
* `coord sched a : Fin (cdim sched)`: the index of `rep sched a` in `reps sched` (`natIndexOf`, a generic
  first-index search on `List Nat`); `repFin sched k : Fin sched.length` is the k-th representative.
  Index bounds, representative membership (`rep_mem_reps`), consistency (`reps_rep`, `rep_idem`), complete
  coverage (`reps_coord`: the representative of every position is the coordinate's entry) and use of every
  coordinate (`coord_repFin`, `coord_surjective`) are proved; `coord_eq_iff_rep` relates coordinates to
  representatives unconditionally.

**Classification on an actual D-aware schedule.** When `relatedPos` is transitive — which it is on
`scheduleD` at an actual return of a block-aligned reflection-invariant start with a correct rotor oracle,
by the coincidence theorem — the representative is the least position of the class (`rep_min_aux`), and
two positions have equal representatives exactly when they are related (`rep_eq_iff`). Hence
`scheduleD_coord_eq_iff`: two positions share a compressed coordinate exactly when their components are equal
or mirror images, derived from the recognition theorem, not assumed. A class has at most two members
(`scheduleD_class_le_two`: by request-component uniqueness the members other than a given one all lie on the
mirror image of its component, hence on one component, hence coincide); nothing says every reflected
partner is present — a represented orbit with one requested member is a singleton — and nothing is said
about self-mirror curves beyond their being singletons' representatives of themselves.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Generic finite helpers -/

/-- The least k < i satisfying p, if any (classically decidable p). -/
noncomputable def firstBelow (p : Nat → Prop) : Nat → Option Nat
  | 0 => none
  | i + 1 =>
    match firstBelow p i with
    | some k => some k
    | none => if p i then some i else none

theorem firstBelow_zero (p : Nat → Prop) : firstBelow p 0 = none := rfl

theorem firstBelow_succ_some (p : Nat → Prop) (i k : Nat) (h : firstBelow p i = some k) :
    firstBelow p (i + 1) = some k := by
  simp only [firstBelow, h]

theorem firstBelow_succ_none (p : Nat → Prop) (i : Nat) (h : firstBelow p i = none) :
    firstBelow p (i + 1) = if p i then some i else none := by
  simp only [firstBelow, h]

theorem firstBelow_none (p : Nat → Prop) : ∀ (i : Nat), firstBelow p i = none → ∀ k, k < i → ¬ p k
  | 0, _, k, hk => absurd hk (Nat.not_lt_zero k)
  | i + 1, h, k, hk => by
    cases hrec : firstBelow p i with
    | some j =>
      rw [firstBelow_succ_some p i j hrec] at h
      cases h
    | none =>
      rw [firstBelow_succ_none p i hrec] at h
      by_cases hp : p i
      · have hp' : p i = True := eq_true hp
        simp only [hp', ↓reduceIte] at h
        cases h
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | heq
        · exact firstBelow_none p i hrec k hlt
        · subst heq
          exact hp

theorem firstBelow_some (p : Nat → Prop) : ∀ (i k : Nat), firstBelow p i = some k →
    k < i ∧ p k ∧ ∀ k', k' < k → ¬ p k'
  | 0, k, h => by
    rw [firstBelow_zero] at h
    cases h
  | i + 1, k, h => by
    cases hrec : firstBelow p i with
    | some j =>
      rw [firstBelow_succ_some p i j hrec] at h
      have hjk : j = k := Option.some.inj h
      subst hjk
      obtain ⟨h1, h2, h3⟩ := firstBelow_some p i j hrec
      exact ⟨Nat.lt_succ_of_lt h1, h2, h3⟩
    | none =>
      rw [firstBelow_succ_none p i hrec] at h
      by_cases hp : p i
      · have hp' : p i = True := eq_true hp
        simp only [hp', ↓reduceIte] at h
        have hik : i = k := Option.some.inj h
        subst hik
        exact ⟨Nat.lt_succ_self i, hp, firstBelow_none p i hrec⟩
      · have hp' : p i = False := eq_false hp
        simp only [hp', ↓reduceIte] at h
        cases h

theorem firstBelow_isSome (p : Nat → Prop) (i k : Nat) (hk : k < i) (hp : p k) :
    ∃ j, firstBelow p i = some j := by
  cases h : firstBelow p i with
  | none => exact absurd hp (firstBelow_none p i h k hk)
  | some j => exact ⟨j, rfl⟩

/-- The first position of a number in a list. -/
def natIndexOf : List Nat → Nat → Option Nat
  | [], _ => none
  | y :: l, x => if y = x then some 0 else (natIndexOf l x).map (· + 1)

theorem natIndexOf_some : ∀ (l : List Nat) (x k : Nat), natIndexOf l x = some k → ∃ h : k < l.length, l[k] = x
  | [], _, _, h => by cases h
  | y :: l, x, k, h => by
    unfold natIndexOf at h
    by_cases hy : y = x
    · simp only [hy, ↓reduceIte] at h
      cases h
      exact ⟨Nat.succ_pos _, hy⟩
    · simp only [hy, ↓reduceIte] at h
      cases hrec : natIndexOf l x with
      | none =>
        rw [hrec] at h
        cases h
      | some k' =>
        rw [hrec] at h
        have h' : k' + 1 = k := Option.some.inj h
        obtain ⟨hlt, hget⟩ := natIndexOf_some l x k' hrec
        subst h'
        refine ⟨by simp only [List.length_cons]; omega, ?_⟩
        rw [List.getElem_cons_succ]
        exact hget

theorem natIndexOf_of_mem : ∀ (l : List Nat) (x : Nat), x ∈ l → ∃ k, natIndexOf l x = some k
  | [], _, h => by cases h
  | y :: l, x, h => by
    unfold natIndexOf
    by_cases hy : y = x
    · simp only [hy, ↓reduceIte]
      exact ⟨0, rfl⟩
    · simp only [hy, ↓reduceIte]
      rcases List.mem_cons.mp h with h | h
      · exact absurd h.symm hy
      · obtain ⟨k, hk⟩ := natIndexOf_of_mem l x h
        exact ⟨k + 1, by rw [hk]; rfl⟩

/-- On a strictly increasing list, the first position of the entry at k is k. -/
theorem natIndexOf_getElem : ∀ (l : List Nat),
    (∀ (a b : Nat) (ha : a < l.length) (hb : b < l.length), a < b → l[a] < l[b]) →
    ∀ (k : Nat) (hk : k < l.length), natIndexOf l l[k] = some k
  | [], _, k, hk => absurd hk (Nat.not_lt_zero k)
  | y :: l, hmono, k, hk => by
    unfold natIndexOf
    cases k with
    | zero =>
      rw [List.getElem_cons_zero]
      simp only [↓reduceIte]
    | succ k =>
      have hk' : k < l.length := by simp only [List.length_cons] at hk; omega
      rw [List.getElem_cons_succ]
      have hne : ¬ y = l[k]'hk' := by
        intro heq
        have := hmono 0 (k + 1) (Nat.succ_pos _) hk (Nat.succ_pos _)
        rw [List.getElem_cons_zero, List.getElem_cons_succ] at this
        omega
      simp only [hne, ↓reduceIte]
      have hmono' : ∀ (a b : Nat) (ha : a < l.length) (hb : b < l.length), a < b → l[a] < l[b] := by
        intro a b ha hb hab
        have := hmono (a + 1) (b + 1) (by simp only [List.length_cons]; omega)
          (by simp only [List.length_cons]; omega) (by omega)
        rw [List.getElem_cons_succ, List.getElem_cons_succ] at this
        exact this
      rw [natIndexOf_getElem l hmono' k hk']
      rfl

/-! ## The relation on positions, the representative, the representatives -/

/-- Positions a and b are in range and their requests are orbit-related (recorded data only). -/
def relatedPos (sched : List ParityRequest) (a b : Nat) : Prop :=
  ∃ (ha : a < sched.length) (hb : b < sched.length), OrbitRelated (sched[a]'ha) (sched[b]'hb)

theorem relatedPos_iff (sched : List ParityRequest) (a b : Nat) (ha : a < sched.length) (hb : b < sched.length) :
    relatedPos sched a b ↔ OrbitRelated (sched[a]'ha) (sched[b]'hb) :=
  ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨ha, hb, h⟩⟩

theorem relatedPos_bounds {sched : List ParityRequest} {a b : Nat} (h : relatedPos sched a b) :
    a < sched.length ∧ b < sched.length := by
  obtain ⟨ha, hb, _⟩ := h
  exact ⟨ha, hb⟩

theorem relatedPos_refl (sched : List ParityRequest) (a : Nat) (ha : a < sched.length) : relatedPos sched a a :=
  ⟨ha, ha, orbitRelated_refl _⟩

theorem relatedPos_symm {sched : List ParityRequest} {a b : Nat} (h : relatedPos sched a b) : relatedPos sched b a := by
  obtain ⟨ha, hb, h⟩ := h
  exact ⟨hb, ha, orbitRelated_symm h⟩

/-- The representative, computed with a fuel bound (structural recursion). -/
noncomputable def repFuel (sched : List ParityRequest) : Nat → Nat → Nat
  | 0, a => a
  | fuel + 1, a =>
    match firstBelow (fun k => relatedPos sched a k) a with
    | some j => repFuel sched fuel j
    | none => a

/-- **The representative of a position**: itself, or the representative of the first earlier related
position. -/
noncomputable def rep (sched : List ParityRequest) (a : Nat) : Nat := repFuel sched a a

theorem repFuel_succ_some (sched : List ParityRequest) (fuel a j : Nat)
    (h : firstBelow (fun k => relatedPos sched a k) a = some j) : repFuel sched (fuel + 1) a = repFuel sched fuel j := by
  simp only [repFuel, h]

theorem repFuel_succ_none (sched : List ParityRequest) (fuel a : Nat)
    (h : firstBelow (fun k => relatedPos sched a k) a = none) : repFuel sched (fuel + 1) a = a := by
  simp only [repFuel, h]

theorem repFuel_le (sched : List ParityRequest) : ∀ (fuel a : Nat), repFuel sched fuel a ≤ a
  | 0, a => Nat.le_refl a
  | fuel + 1, a => by
    cases h : firstBelow (fun k => relatedPos sched a k) a with
    | some j =>
      rw [repFuel_succ_some sched fuel a j h]
      have hj := (firstBelow_some _ a j h).1
      exact Nat.le_trans (repFuel_le sched fuel j) (Nat.le_of_lt hj)
    | none =>
      rw [repFuel_succ_none sched fuel a h]
      exact Nat.le_refl a

theorem repFuel_succ_of_le (sched : List ParityRequest) : ∀ (fuel a : Nat), a ≤ fuel →
    repFuel sched (fuel + 1) a = repFuel sched fuel a
  | 0, a, ha => by
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero ha
    subst ha0
    rw [repFuel_succ_none sched 0 0 (firstBelow_zero _)]
    rfl
  | fuel + 1, a, ha => by
    cases h : firstBelow (fun k => relatedPos sched a k) a with
    | some j =>
      rw [repFuel_succ_some sched (fuel + 1) a j h, repFuel_succ_some sched fuel a j h]
      have hj := (firstBelow_some _ a j h).1
      exact repFuel_succ_of_le sched fuel j (by omega)
    | none => rw [repFuel_succ_none sched (fuel + 1) a h, repFuel_succ_none sched fuel a h]

theorem repFuel_eq_rep (sched : List ParityRequest) : ∀ (fuel a : Nat), a ≤ fuel → repFuel sched fuel a = rep sched a
  | 0, a, ha => by
    have ha0 : a = 0 := Nat.eq_zero_of_le_zero ha
    subst ha0
    rfl
  | fuel + 1, a, ha => by
    rcases Nat.lt_or_eq_of_le ha with hlt | heq
    · rw [repFuel_succ_of_le sched fuel a (Nat.le_of_lt_succ hlt)]
      exact repFuel_eq_rep sched fuel a (Nat.le_of_lt_succ hlt)
    · subst heq
      rfl

theorem rep_of_some (sched : List ParityRequest) (a j : Nat)
    (h : firstBelow (fun k => relatedPos sched a k) a = some j) : rep sched a = rep sched j := by
  have hj := (firstBelow_some _ a j h).1
  cases a with
  | zero => exact absurd hj (Nat.not_lt_zero j)
  | succ fuel =>
    show repFuel sched (fuel + 1) (fuel + 1) = rep sched j
    rw [repFuel_succ_some sched fuel (fuel + 1) j h]
    exact repFuel_eq_rep sched fuel j (Nat.le_of_lt_succ hj)

theorem rep_of_none (sched : List ParityRequest) (a : Nat)
    (h : firstBelow (fun k => relatedPos sched a k) a = none) : rep sched a = a := by
  cases a with
  | zero => rfl
  | succ fuel =>
    show repFuel sched (fuel + 1) (fuel + 1) = fuel + 1
    rw [repFuel_succ_none sched fuel (fuel + 1) h]

/-- Representatives precede their positions. -/
theorem rep_le (sched : List ParityRequest) (a : Nat) : rep sched a ≤ a := repFuel_le sched a a

theorem rep_idem_aux (sched : List ParityRequest) : ∀ (m a : Nat), a < m → rep sched (rep sched a) = rep sched a
  | 0, a, ha => absurd ha (Nat.not_lt_zero a)
  | m + 1, a, ha => by
    cases h : firstBelow (fun k => relatedPos sched a k) a with
    | some j =>
      rw [rep_of_some sched a j h]
      have hj := (firstBelow_some _ a j h).1
      exact rep_idem_aux sched m j (by omega)
    | none => rw [rep_of_none sched a h, rep_of_none sched a h]

/-- **Representative consistency**: a representative is its own representative. -/
theorem rep_idem (sched : List ParityRequest) (a : Nat) : rep sched (rep sched a) = rep sched a :=
  rep_idem_aux sched (a + 1) a (Nat.lt_succ_self a)

theorem rep_lt_of_ne (sched : List ParityRequest) (a : Nat) (h : rep sched a ≠ a) : rep sched a < a :=
  Nat.lt_of_le_of_ne (rep_le sched a) h

/-- **Minimality under transitivity.** When the relation is transitive (reflexivity and symmetry hold
unconditionally), the representative of a position is related to it and is the least related position. -/
theorem rep_min_aux (sched : List ParityRequest)
    (htrans : ∀ a b c, relatedPos sched a b → relatedPos sched b c → relatedPos sched a c) :
    ∀ (m a : Nat), a < m → a < sched.length →
      relatedPos sched a (rep sched a) ∧ ∀ k, relatedPos sched a k → rep sched a ≤ k
  | 0, a, ha, _ => absurd ha (Nat.not_lt_zero a)
  | m + 1, a, ha, han => by
    cases h : firstBelow (fun k => relatedPos sched a k) a with
    | some j =>
      obtain ⟨hj, hrel, _⟩ := firstBelow_some _ a j h
      have hrel' : relatedPos sched a j := hrel
      have hjn : j < sched.length := (relatedPos_bounds hrel').2
      obtain ⟨ih1, ih2⟩ := rep_min_aux sched htrans m j (by omega) hjn
      rw [rep_of_some sched a j h]
      refine ⟨htrans a j _ hrel' ih1, ?_⟩
      intro k hk
      exact ih2 k (htrans j a k (relatedPos_symm hrel') hk)
    | none =>
      rw [rep_of_none sched a h]
      refine ⟨relatedPos_refl sched a han, ?_⟩
      intro k hk
      apply Classical.byContradiction
      intro hle
      have hka : k < a := Nat.not_le.mp hle
      exact firstBelow_none _ a h k hka hk

theorem rep_related (sched : List ParityRequest)
    (htrans : ∀ a b c, relatedPos sched a b → relatedPos sched b c → relatedPos sched a c)
    (a : Nat) (ha : a < sched.length) : relatedPos sched a (rep sched a) :=
  (rep_min_aux sched htrans (a + 1) a (Nat.lt_succ_self a) ha).1

/-- **Equal representatives exactly when related** (under transitivity). -/
theorem rep_eq_iff (sched : List ParityRequest)
    (htrans : ∀ a b c, relatedPos sched a b → relatedPos sched b c → relatedPos sched a c)
    (a b : Nat) (ha : a < sched.length) (hb : b < sched.length) :
    rep sched a = rep sched b ↔ relatedPos sched a b := by
  obtain ⟨ha1, ha2⟩ := rep_min_aux sched htrans (a + 1) a (Nat.lt_succ_self a) ha
  obtain ⟨hb1, hb2⟩ := rep_min_aux sched htrans (b + 1) b (Nat.lt_succ_self b) hb
  constructor
  · intro heq
    have h1 : relatedPos sched a (rep sched b) := heq ▸ ha1
    exact htrans a (rep sched b) b h1 (relatedPos_symm hb1)
  · intro hrel
    apply Nat.le_antisymm
    · exact ha2 (rep sched b) (htrans a b (rep sched b) hrel hb1)
    · exact hb2 (rep sched a) (htrans b a (rep sched a) (relatedPos_symm hrel) ha1)

/-! ## The representatives list and the compressed coordinates -/

/-- The positions that are their own representatives, in increasing order. -/
noncomputable def reps (sched : List ParityRequest) : List Nat :=
  (List.range sched.length).filter (fun a => decide (rep sched a = a))

/-- The compressed dimension: one coordinate per represented orbit. -/
noncomputable def cdim (sched : List ParityRequest) : Nat := (reps sched).length

theorem mem_reps (sched : List ParityRequest) (a : Nat) : a ∈ reps sched ↔ a < sched.length ∧ rep sched a = a := by
  unfold reps
  rw [List.mem_filter, List.mem_range, decide_eq_true_iff]

/-- **The compressed dimension is at most the schedule length.** -/
theorem cdim_le (sched : List ParityRequest) : cdim sched ≤ sched.length := by
  unfold cdim reps
  have := List.length_filter_le (fun a => decide (rep sched a = a)) (List.range sched.length)
  rw [List.length_range] at this
  exact this

/-- The empty schedule has no coordinates. -/
theorem cdim_nil : cdim [] = 0 := rfl

theorem reps_nil : reps [] = [] := rfl

theorem reps_pairwise (sched : List ParityRequest) : List.Pairwise (· < ·) (reps sched) :=
  List.Pairwise.filter _ List.pairwise_lt_range

/-- The representatives list is strictly increasing. -/
theorem reps_strictMono (sched : List ParityRequest) (a b : Nat) (ha : a < (reps sched).length)
    (hb : b < (reps sched).length) (hab : a < b) : (reps sched)[a] < (reps sched)[b] :=
  (List.pairwise_iff_getElem.mp (reps_pairwise sched)) a b ha hb hab

/-- **Representative membership**: the representative of every position is a representative. -/
theorem rep_mem_reps (sched : List ParityRequest) (a : Nat) (ha : a < sched.length) : rep sched a ∈ reps sched :=
  (mem_reps sched _).mpr ⟨Nat.lt_of_le_of_lt (rep_le sched a) ha, rep_idem sched a⟩

/-- Index bounds: every representative is a schedule position. -/
theorem reps_lt (sched : List ParityRequest) (k : Nat) (hk : k < cdim sched) : (reps sched)[k] < sched.length :=
  ((mem_reps sched _).mp (List.getElem_mem hk)).1

theorem reps_rep (sched : List ParityRequest) (k : Nat) (hk : k < cdim sched) :
    rep sched ((reps sched)[k]) = (reps sched)[k] :=
  ((mem_reps sched _).mp (List.getElem_mem hk)).2

/-- The compressed coordinate of a position, as a number: the first index of its representative. -/
noncomputable def coordNat (sched : List ParityRequest) (a : Nat) : Nat :=
  (natIndexOf (reps sched) (rep sched a)).getD 0

theorem coordNat_spec (sched : List ParityRequest) (a : Nat) (ha : a < sched.length) :
    ∃ h : coordNat sched a < cdim sched, (reps sched)[coordNat sched a] = rep sched a := by
  obtain ⟨k, hk⟩ := natIndexOf_of_mem _ _ (rep_mem_reps sched a ha)
  obtain ⟨hlt, hget⟩ := natIndexOf_some _ _ k hk
  unfold coordNat
  rw [hk]
  exact ⟨hlt, hget⟩

/-- **The compressed coordinate** of a schedule position. -/
noncomputable def coord (sched : List ParityRequest) (a : Fin sched.length) : Fin (cdim sched) :=
  ⟨coordNat sched a.1, (coordNat_spec sched a.1 a.2).1⟩

/-- The k-th representative, as a schedule position. -/
noncomputable def repFin (sched : List ParityRequest) (k : Fin (cdim sched)) : Fin sched.length :=
  ⟨(reps sched)[k.1]'k.2, reps_lt sched k.1 k.2⟩

/-- The representative of a position, as a schedule position. -/
noncomputable def repPos (sched : List ParityRequest) (a : Fin sched.length) : Fin sched.length :=
  ⟨rep sched a.1, Nat.lt_of_le_of_lt (rep_le sched a.1) a.2⟩

/-- **Complete coverage**: the entry of a position's coordinate is its representative. -/
theorem reps_coord (sched : List ParityRequest) (a : Fin sched.length) :
    (reps sched)[(coord sched a).1]'(coord sched a).2 = rep sched a.1 :=
  (coordNat_spec sched a.1 a.2).2

theorem repFin_coord (sched : List ParityRequest) (a : Fin sched.length) : repFin sched (coord sched a) = repPos sched a :=
  Fin.ext (reps_coord sched a)

/-- **Every coordinate is used**: the coordinate of the k-th representative is k. -/
theorem coord_repFin (sched : List ParityRequest) (k : Fin (cdim sched)) : coord sched (repFin sched k) = k := by
  apply Fin.ext
  show coordNat sched ((reps sched)[k.1]'k.2) = k.1
  unfold coordNat
  rw [reps_rep sched k.1 k.2, natIndexOf_getElem (reps sched) (reps_strictMono sched) k.1 k.2]
  rfl

theorem coord_surjective (sched : List ParityRequest) (k : Fin (cdim sched)) : ∃ a, coord sched a = k :=
  ⟨repFin sched k, coord_repFin sched k⟩

/-- Equal coordinates exactly when equal representatives (unconditional). -/
theorem coord_eq_iff_rep (sched : List ParityRequest) (a b : Fin sched.length) :
    coord sched a = coord sched b ↔ rep sched a.1 = rep sched b.1 := by
  constructor
  · intro h
    rw [← reps_coord sched a, ← reps_coord sched b, h]
  · intro h
    apply Fin.ext
    show coordNat sched a.1 = coordNat sched b.1
    unfold coordNat
    rw [h]

theorem coord_repPos (sched : List ParityRequest) (a : Fin sched.length) : coord sched (repPos sched a) = coord sched a :=
  (coord_eq_iff_rep sched _ _).mpr (rep_idem sched a.1)

/-- Determinism from the recorded data: the partition is a function of the request list alone. -/
theorem partition_det {sched sched' : List ParityRequest} (h : sched' = sched) :
    cdim sched' = cdim sched ∧ reps sched' = reps sched ∧ ∀ a, rep sched' a = rep sched a := by
  subst h
  exact ⟨rfl, rfl, fun _ => rfl⟩

/-! ## Classification on an actual D-aware schedule -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat}

/-- Relatedness of positions is the semantic orbit relation of their entries. -/
theorem scheduleD_relatedPos_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat)) (a b : Nat)
    (ha : a < (scheduleD R o ov items).length) (hbn : b < (scheduleD R o ov items).length) :
    relatedPos (scheduleD R o ov items) a b ↔
      SameOrbit (tiling (lapIter i σ₀)) ((scheduleD R o ov items)[a]).entry ((scheduleD R o ov items)[b]).entry := by
  rw [relatedPos_iff _ a b ha hbn]
  exact scheduleD_orbitRelated_iff hR hb hρ o ho ov items _ _ (List.getElem_mem ha) (List.getElem_mem hbn)

/-- Transitivity on the actual schedule, from the semantic equivalence. -/
theorem scheduleD_relatedPos_trans (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat)) (a b c : Nat)
    (h1 : relatedPos (scheduleD R o ov items) a b) (h2 : relatedPos (scheduleD R o ov items) b c) :
    relatedPos (scheduleD R o ov items) a c := by
  have hab := relatedPos_bounds h1
  have hbc := relatedPos_bounds h2
  rw [scheduleD_relatedPos_iff hR hb hρ o ho ov items a b hab.1 hab.2] at h1
  rw [scheduleD_relatedPos_iff hR hb hρ o ho ov items b c hbc.1 hbc.2] at h2
  rw [scheduleD_relatedPos_iff hR hb hρ o ho ov items a c hab.1 hbc.2]
  exact sameOrbit_trans (lapIter_reflect i σ₀ hρ) h1 h2

/-- The representative of a position lies in its orbit. -/
theorem scheduleD_rep_sameOrbit (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat)) (a : Nat)
    (ha : a < (scheduleD R o ov items).length) :
    SameOrbit (tiling (lapIter i σ₀)) ((scheduleD R o ov items)[a]).entry
      ((scheduleD R o ov items)[rep (scheduleD R o ov items) a]'(Nat.lt_of_le_of_lt (rep_le _ a) ha)).entry := by
  have h := rep_related (scheduleD R o ov items) (scheduleD_relatedPos_trans hR hb hρ o ho ov items) a ha
  rw [scheduleD_relatedPos_iff hR hb hρ o ho ov items a _ ha (Nat.lt_of_le_of_lt (rep_le _ a) ha)] at h
  exact h

/-- **Equal representatives exactly when the components are equal or mirror images.** -/
theorem scheduleD_rep_eq_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat)) (a b : Nat)
    (ha : a < (scheduleD R o ov items).length) (hbn : b < (scheduleD R o ov items).length) :
    rep (scheduleD R o ov items) a = rep (scheduleD R o ov items) b ↔
      SameOrbit (tiling (lapIter i σ₀)) ((scheduleD R o ov items)[a]).entry ((scheduleD R o ov items)[b]).entry := by
  rw [rep_eq_iff _ (scheduleD_relatedPos_trans hR hb hρ o ho ov items) a b ha hbn]
  exact scheduleD_relatedPos_iff hR hb hρ o ho ov items a b ha hbn

/-- **Classification**: two positions share a compressed coordinate exactly when their components are equal
or mirror images — derived from the recognition theorem. -/
theorem scheduleD_coord_eq_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (a b : Fin (scheduleD R o ov items).length) :
    coord (scheduleD R o ov items) a = coord (scheduleD R o ov items) b ↔
      SameOrbit (tiling (lapIter i σ₀)) ((scheduleD R o ov items)[a.1]'a.2).entry
        ((scheduleD R o ov items)[b.1]'b.2).entry := by
  rw [coord_eq_iff_rep]
  exact scheduleD_rep_eq_iff hR hb hρ o ho ov items a.1 b.1 a.2 b.2

/-- **A class has at most two members**: two positions other than a given one sharing its coordinate lie on
the mirror image of its component (request-component uniqueness excludes its own component), hence on one
component, hence coincide. -/
theorem scheduleD_class_le_two (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hρ : ReflInvariant σ₀)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ov : {u : Cell // ¬ R.erase.NDom u} → Bool) (items : List (DecisionContext × Nat))
    (a b b' : Fin (scheduleD R o ov items).length)
    (hab : coord (scheduleD R o ov items) a = coord (scheduleD R o ov items) b)
    (hab' : coord (scheduleD R o ov items) a = coord (scheduleD R o ov items) b') (hb₁ : b ≠ a) (hb₂ : b' ≠ a) :
    b = b' := by
  have h1 := (scheduleD_coord_eq_iff hR hb hρ o ho ov items a b).mp hab
  have h2 := (scheduleD_coord_eq_iff hR hb hρ o ho ov items a b').mp hab'
  have hne1 : a.1 ≠ b.1 := fun h => hb₁ (Fin.ext h.symm)
  have hne2 : a.1 ≠ b'.1 := fun h => hb₂ (Fin.ext h.symm)
  have hd1 := scheduleD_pos_distinct hR hb o ho ov items a.1 b.1 a.2 b.2 hne1
  have hd2 := scheduleD_pos_distinct hR hb o ho ov items a.1 b'.1 a.2 b'.2 hne2
  rcases h1 with h1 | h1
  · exact absurd h1 hd1
  rcases h2 with h2 | h2
  · exact absurd h2 hd2
  apply Fin.ext
  apply Classical.byContradiction
  intro hne
  exact scheduleD_pos_distinct hR hb o ho ov items b.1 b'.1 b.2 b'.2 hne
    ((tiling (lapIter i σ₀)).curveGraph.connected_trans ((tiling (lapIter i σ₀)).curveGraph.connected_symm h1) h2)

end Actual

end TurmiteLean.Parity
