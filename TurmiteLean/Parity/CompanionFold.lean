import TurmiteLean.Parity.CompanionTracing

/-!
# The fold over the complete reconstructed site list

The node-(5) input is the site list of the reviewed prefix reconstruction, `siteListOf R D = sitesOf R
(reconstructGamma R D).path`, and nothing else: `node5 R D o b` traces it only when the prefix reconstruction
is closed and otherwise returns the prefix outcome as a failure (`Node5Output.prefixIncomplete`) — a partial
site list is never consumed as complete (`node5_of_closed`, `node5_of_not_closed`). Budgets are a function of
the site POSITIONS, `Fin sites.length → Nat`, so every site receives its own budget and none is truncated or
omitted (`foldSites_getElem`, `foldSites_sites`, `foldSites_fuel`).

The fold `foldSites R o sites b` traces each site's representative `⟨x, u⟩` with its budget and keeps a
receipt (`SiteReceipt`: the site, its budget, the starting representative, the result — outcome, recorded
visits with their tiles, transcript); every receipt is the execution itself (`foldSites_mem`); the combined
transcript is the ordered concatenation of the receipts' transcripts (`SiteReceipt.combined`,
`foldSites_combined_mem`); every question is a rotor question outside the old material
(`foldSites_rotorOutside`); the event bound is the budgets plus one normalisation event per site
(`foldSites_combined_length`); and the whole fold is finite-footprint deterministic (`foldSites_det`: an oracle
returning the recorded answers on the recorded questions of one execution gives the same receipts — derived
step by step through the fold).

The site list itself has no duplicate entries and no repeated site cells, for ANY recorded path, from the
count-one filter alone (`sitesOf_cells_nodup`, `sitesOf_nodup`). Several sites may lie on one companion: the
fold traces each site independently, assumes no correspondence between sites and components, and the
aggregate `completedArcs` collects the arcs of the CLOSED receipts only (an exhausted receipt contributes
nothing there; `allArcs` collects every recorded arc, with only its soundness guarantee); `dedupArcs` removes
duplicates with membership preserved (`mem_dedupArcs`) and no repeated entry (`dedupArcs_nodup`); recorded
tiles at overlapping cells — within one receipt or across receipts — agree (`foldSites_tiles_agree`).
`AllClosed` is the explicit premise under which the aggregate is claimed complete (`CompanionCoverage.lean`).
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Duplicate-free arc lists -/

/-- Remove duplicate stored arcs, keeping the last occurrence of each. -/
noncomputable def dedupArcs : List StoredArc → List StoredArc
  | [] => []
  | a :: l => if a ∈ l then dedupArcs l else a :: dedupArcs l

theorem mem_dedupArcs (l : List StoredArc) (a : StoredArc) : a ∈ dedupArcs l ↔ a ∈ l := by
  induction l with
  | nil => simp [dedupArcs]
  | cons b l ih =>
    unfold dedupArcs
    by_cases hb : b ∈ l
    · simp only [hb, ↓reduceIte]
      rw [ih]
      constructor
      · intro h; exact List.mem_cons_of_mem b h
      · intro h
        rcases List.mem_cons.mp h with h | h
        · rw [h]; exact hb
        · exact h
    · simp only [hb, ↓reduceIte]
      constructor
      · intro h
        rcases List.mem_cons.mp h with h | h
        · rw [h]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem b (ih.mp h)
      · intro h
        rcases List.mem_cons.mp h with h | h
        · rw [h]; exact List.mem_cons_self ..
        · exact List.mem_cons_of_mem b (ih.mpr h)

theorem dedupArcs_nodup (l : List StoredArc) : (dedupArcs l).Nodup := by
  induction l with
  | nil => simp [dedupArcs]
  | cons b l ih =>
    unfold dedupArcs
    by_cases hb : b ∈ l
    · simp only [hb, ↓reduceIte]; exact ih
    · simp only [hb, ↓reduceIte]
      exact List.nodup_cons.mpr ⟨fun h => hb ((mem_dedupArcs l b).mp h), ih⟩

/-! ## The site list has no duplicate entries and no repeated cells -/

/-- A list in which every cell is counted at most once has pairwise distinct cells. -/
theorem pairwise_cell_of_countP_le_one : ∀ (l : List LatticeHalfEdge),
    (∀ x, l.countP (fun e => decide (e.cell = x)) ≤ 1) → l.Pairwise (fun a b => a.cell ≠ b.cell)
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb hab
      have h1 := h a.cell
      rw [List.countP_cons] at h1
      have hpos : 0 < l.countP (fun e => decide (e.cell = a.cell)) :=
        List.countP_pos_iff.mpr ⟨b, hb, decide_eq_true_iff.mpr hab.symm⟩
      have hself : (if decide (a.cell = a.cell) = true then 1 else 0) = 1 := by
        simp
      omega
    · apply pairwise_cell_of_countP_le_one l
      intro x
      have h1 := h x
      rw [List.countP_cons] at h1
      omega

/-- Every site cell is counted at most once among the recorded states that pass the count-one filter. -/
theorem sitesOf_filter_countP_le_one (R : StoredArcState) (path : List LatticeHalfEdge) (x : Cell) :
    (path.filter (fun e => decide (passCountOf path e.cell = 1 ∧ parityAt R e.cell = some 1))).countP
      (fun e => decide (e.cell = x)) ≤ 1 := by
  by_cases hpos : 0 < (path.filter (fun e => decide (passCountOf path e.cell = 1 ∧ parityAt R e.cell = some 1))).countP
      (fun e => decide (e.cell = x))
  · obtain ⟨e, he, hex⟩ := List.countP_pos_iff.mp hpos
    obtain ⟨_, hcond⟩ := List.mem_filter.mp he
    have hcond' : passCountOf path e.cell = 1 ∧ parityAt R e.cell = some 1 := decide_eq_true_iff.mp hcond
    have hx : e.cell = x := decide_eq_true_iff.mp hex
    have hsub : (path.filter (fun e => decide (passCountOf path e.cell = 1 ∧ parityAt R e.cell = some 1))).Sublist path :=
      List.filter_sublist
    have hle := List.Sublist.countP_le (p := fun e : LatticeHalfEdge => decide (e.cell = x)) hsub
    have hone : path.countP (fun e => decide (e.cell = x)) = 1 := by
      rw [← hx]
      exact hcond'.1
    omega
  · omega

/-- **The site list has pairwise distinct cells** (for any recorded path, from the count-one filter). -/
theorem sitesOf_cells_pairwise (R : StoredArcState) (path : List LatticeHalfEdge) :
    (sitesOf R path).Pairwise (fun s s' => s.1 ≠ s'.1) := by
  unfold sitesOf
  rw [List.pairwise_map]
  exact pairwise_cell_of_countP_le_one _ (sitesOf_filter_countP_le_one R path)

/-- No repeated site cell. -/
theorem sitesOf_cells_nodup (R : StoredArcState) (path : List LatticeHalfEdge) :
    ((sitesOf R path).map Prod.fst).Nodup := by
  show List.Pairwise _ _
  rw [List.pairwise_map]
  exact sitesOf_cells_pairwise R path

/-- No duplicate entry. -/
theorem sitesOf_nodup (R : StoredArcState) (path : List LatticeHalfEdge) : (sitesOf R path).Nodup := by
  show List.Pairwise _ _
  exact List.Pairwise.imp (fun h heq => h (congrArg Prod.fst heq)) (sitesOf_cells_pairwise R path)

/-! ## Per-trace facts of the public tracer -/

section Trace
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)

theorem traceCompanion_rotorOutside (p₀ : LatticeHalfEdge) (fuel : Nat) :
    ∀ q ∈ (traceCompanion R o p₀ fuel).transcript, q.RotorOutside R := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact normalise2Q_rotorOutside R o p₀ q h
  · exact traverse2From_rotorOutside R o _ fuel _ [] q h

theorem traceCompanion_lawful (p₀ : LatticeHalfEdge) (fuel : Nat) :
    ∀ q ∈ (traceCompanion R o p₀ fuel).transcript, q.Lawful R :=
  fun q hq => Query.lawful_of_rotorOutside R q (traceCompanion_rotorOutside R o p₀ fuel q hq)

/-- Recorded-geometry provenance of the public tracer: every recorded tile is the lookup tiling's tile. -/
theorem traceCompanion_tile (p₀ : LatticeHalfEdge) (fuel : Nat) (v : Visit)
    (hv : v ∈ (traceCompanion R o p₀ fuel).path) : v.tile = lookupTiling2 R o v.state.cell := by
  rcases traverse2From_tile R o _ fuel _ [] v hv with h | h
  · cases h
  · exact h

/-- At most `fuel` events in the traversal plus one for the normalisation. -/
theorem traceCompanion_transcript_length (p₀ : LatticeHalfEdge) (fuel : Nat) :
    (traceCompanion R o p₀ fuel).transcript.length ≤ fuel + 1 := by
  show ((normalise2Q R o p₀).2 ++ _).length ≤ _
  rw [List.length_append]
  have h1 := normalise2Q_length R o p₀
  obtain ⟨m, hm, _, h2⟩ := traverse2From_length R o (normalise2Q R o p₀).1 fuel (normalise2Q R o p₀).1 []
  omega

end Trace

/-! ## Receipts and the fold -/

/-- A per-site receipt: the site, its budget, the starting representative, the result (outcome, recorded
visits with their tiles, transcript). -/
structure SiteReceipt where
  site : Cell × Side
  fuel : Nat
  start : LatticeHalfEdge
  result : CompResult

/-- The stored arcs of the receipt's recorded visits (from the recorded geometry). -/
def SiteReceipt.arcs (rc : SiteReceipt) : List StoredArc := rc.result.path.map Visit.arc

/-- The ordered concatenation of the receipts' transcripts. -/
def SiteReceipt.combined : List SiteReceipt → List Query
  | [] => []
  | rc :: rs => rc.result.transcript ++ SiteReceipt.combined rs

theorem SiteReceipt.combined_cons (rc : SiteReceipt) (rs : List SiteReceipt) :
    SiteReceipt.combined (rc :: rs) = rc.result.transcript ++ SiteReceipt.combined rs := rfl

theorem SiteReceipt.mem_combined : ∀ (rs : List SiteReceipt) (q : Query),
    q ∈ SiteReceipt.combined rs ↔ ∃ rc ∈ rs, q ∈ rc.result.transcript
  | [], q => by
    constructor
    · intro h; cases h
    · rintro ⟨rc, h, _⟩; cases h
  | rc :: rs, q => by
    rw [SiteReceipt.combined_cons, List.mem_append, SiteReceipt.mem_combined rs q]
    constructor
    · rintro (h | ⟨rc', hrc', h⟩)
      · exact ⟨rc, List.mem_cons_self .., h⟩
      · exact ⟨rc', List.mem_cons_of_mem _ hrc', h⟩
    · rintro ⟨rc', hrc', h⟩
      rcases List.mem_cons.mp hrc' with h' | h'
      · subst h'
        exact Or.inl h
      · exact Or.inr ⟨rc', h', h⟩

/-- All closed: the explicit premise of aggregate completeness. -/
def AllClosed (rs : List SiteReceipt) : Prop := ∀ rc ∈ rs, rc.result.outcome = .closed

/-- The arcs of the CLOSED receipts (an exhausted receipt contributes nothing). -/
def completedArcs (rs : List SiteReceipt) : List StoredArc :=
  (rs.filter (fun rc => rc.result.outcome.isClosed)).flatMap SiteReceipt.arcs

/-- Every recorded arc, closed or not — only its soundness is ever claimed. -/
def allArcs (rs : List SiteReceipt) : List StoredArc := rs.flatMap SiteReceipt.arcs

theorem mem_completedArcs (rs : List SiteReceipt) (a : StoredArc) :
    a ∈ completedArcs rs ↔ ∃ rc ∈ rs, rc.result.outcome = .closed ∧ a ∈ rc.arcs := by
  unfold completedArcs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨rc, hrc, ha⟩
    obtain ⟨hmem, hcl⟩ := List.mem_filter.mp hrc
    exact ⟨rc, hmem, (CompOutcome.isClosed_iff _).mp hcl, ha⟩
  · rintro ⟨rc, hmem, hcl, ha⟩
    exact ⟨rc, List.mem_filter.mpr ⟨hmem, (CompOutcome.isClosed_iff _).mpr hcl⟩, ha⟩

theorem mem_allArcs (rs : List SiteReceipt) (a : StoredArc) : a ∈ allArcs rs ↔ ∃ rc ∈ rs, a ∈ rc.arcs := by
  unfold allArcs
  rw [List.mem_flatMap]

theorem completedArcs_subset_allArcs (rs : List SiteReceipt) (a : StoredArc) (h : a ∈ completedArcs rs) :
    a ∈ allArcs rs := by
  obtain ⟨rc, hrc, _, ha⟩ := (mem_completedArcs rs a).mp h
  exact (mem_allArcs rs a).mpr ⟨rc, hrc, ha⟩

/-- Under `AllClosed` the two collections coincide. -/
theorem completedArcs_eq_allArcs (rs : List SiteReceipt) (h : AllClosed rs) (a : StoredArc) :
    a ∈ completedArcs rs ↔ a ∈ allArcs rs := by
  rw [mem_completedArcs, mem_allArcs]
  constructor
  · rintro ⟨rc, hrc, _, ha⟩
    exact ⟨rc, hrc, ha⟩
  · rintro ⟨rc, hrc, ha⟩
    exact ⟨rc, hrc, h rc hrc, ha⟩

theorem SiteReceipt.mem_arcs (rc : SiteReceipt) (a : StoredArc) :
    a ∈ rc.arcs ↔ ∃ v ∈ rc.result.path, a = v.arc := by
  unfold SiteReceipt.arcs
  rw [List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩

section Fold
variable (R : StoredArcState) (o : {c : Cell // ¬ R.Material c} → Rotor)

/-- **The fold**: trace every site's representative with its own budget, in order. -/
noncomputable def foldSites : (sites : List (Cell × Side)) → (Fin sites.length → Nat) → List SiteReceipt
  | [], _ => []
  | s :: rest, b =>
    ⟨s, b ⟨0, Nat.succ_pos _⟩, ⟨s.1, s.2⟩, traceCompanion R o ⟨s.1, s.2⟩ (b ⟨0, Nat.succ_pos _⟩)⟩ ::
      foldSites rest (fun k => b ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)

theorem foldSites_nil (b : Fin ([] : List (Cell × Side)).length → Nat) : foldSites R o [] b = [] := rfl

theorem foldSites_cons (s : Cell × Side) (rest : List (Cell × Side)) (b : Fin (s :: rest).length → Nat) :
    foldSites R o (s :: rest) b =
      ⟨s, b ⟨0, Nat.succ_pos _⟩, ⟨s.1, s.2⟩, traceCompanion R o ⟨s.1, s.2⟩ (b ⟨0, Nat.succ_pos _⟩)⟩ ::
        foldSites R o rest (fun k => b ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) := rfl

/-- One receipt per site. -/
theorem foldSites_length : ∀ (sites : List (Cell × Side)) (b : Fin sites.length → Nat),
    (foldSites R o sites b).length = sites.length
  | [], _ => rfl
  | s :: rest, b => by
    rw [foldSites_cons, List.length_cons, foldSites_length rest]
    rfl

/-- **Alignment**: the receipts list the sites in order, duplicates included. -/
theorem foldSites_sites : ∀ (sites : List (Cell × Side)) (b : Fin sites.length → Nat),
    (foldSites R o sites b).map (fun rc => rc.site) = sites
  | [], _ => rfl
  | s :: rest, b => by
    rw [foldSites_cons, List.map_cons, foldSites_sites rest]

/-- **Exact alignment by position**: the k-th receipt is the k-th site with the k-th budget. -/
theorem foldSites_getElem : ∀ (sites : List (Cell × Side)) (b : Fin sites.length → Nat) (k : Nat)
    (hk : k < sites.length),
    (foldSites R o sites b)[k]'(by rw [foldSites_length]; exact hk) =
      ⟨sites[k], b ⟨k, hk⟩, ⟨sites[k].1, sites[k].2⟩, traceCompanion R o ⟨sites[k].1, sites[k].2⟩ (b ⟨k, hk⟩)⟩
  | [], _, k, hk => absurd hk (Nat.not_lt_zero k)
  | _ :: _, _, 0, _ => rfl
  | _ :: rest, b, k + 1, hk =>
    foldSites_getElem rest (fun k => b ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) k (Nat.lt_of_succ_lt_succ hk)

theorem foldSites_fuel (sites : List (Cell × Side)) (b : Fin sites.length → Nat) (k : Nat) (hk : k < sites.length) :
    ((foldSites R o sites b)[k]'(by rw [foldSites_length]; exact hk)).fuel = b ⟨k, hk⟩ := by
  rw [foldSites_getElem]

/-- **Every receipt is the execution itself**: its start is its site's representative and its result is the
public trace of that start with its budget; its site is in the list. -/
theorem foldSites_mem : ∀ (sites : List (Cell × Side)) (b : Fin sites.length → Nat) (rc : SiteReceipt),
    rc ∈ foldSites R o sites b →
    rc.start = ⟨rc.site.1, rc.site.2⟩ ∧ rc.result = traceCompanion R o rc.start rc.fuel ∧ rc.site ∈ sites
  | [], _, rc, h => by cases h
  | s :: rest, b, rc, h => by
    rw [foldSites_cons] at h
    rcases List.mem_cons.mp h with h | h
    · subst h
      exact ⟨rfl, rfl, List.mem_cons_self ..⟩
    · obtain ⟨h1, h2, h3⟩ := foldSites_mem rest _ rc h
      exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩

/-- Conversely every site in the list has a receipt. -/
theorem foldSites_site_covered (sites : List (Cell × Side)) (b : Fin sites.length → Nat) (s : Cell × Side)
    (hs : s ∈ sites) : ∃ rc ∈ foldSites R o sites b, rc.site = s := by
  have h := foldSites_sites R o sites b
  rw [← h] at hs
  obtain ⟨rc, hrc, hrs⟩ := List.mem_map.mp hs
  exact ⟨rc, hrc, hrs⟩

theorem foldSites_combined_mem (sites : List (Cell × Side)) (b : Fin sites.length → Nat) (q : Query) :
    q ∈ SiteReceipt.combined (foldSites R o sites b) ↔ ∃ rc ∈ foldSites R o sites b, q ∈ rc.result.transcript :=
  SiteReceipt.mem_combined _ q

/-- **Lawful access of the whole fold**: every question is a rotor question outside the old material. -/
theorem foldSites_rotorOutside (sites : List (Cell × Side)) (b : Fin sites.length → Nat) :
    ∀ q ∈ SiteReceipt.combined (foldSites R o sites b), q.RotorOutside R := by
  intro q hq
  obtain ⟨rc, hrc, hq'⟩ := (foldSites_combined_mem R o sites b q).mp hq
  obtain ⟨_, hres, _⟩ := foldSites_mem R o sites b rc hrc
  rw [hres] at hq'
  exact traceCompanion_rotorOutside R o _ _ q hq'

theorem foldSites_lawful (sites : List (Cell × Side)) (b : Fin sites.length → Nat) :
    ∀ q ∈ SiteReceipt.combined (foldSites R o sites b), q.Lawful R :=
  fun q hq => Query.lawful_of_rotorOutside R q (foldSites_rotorOutside R o sites b q hq)

/-- The event budget of the fold: each site's budget plus one normalisation event. -/
def budgetTotal : (sites : List (Cell × Side)) → (Fin sites.length → Nat) → Nat
  | [], _ => 0
  | _ :: rest, b => (b ⟨0, Nat.succ_pos _⟩ + 1) + budgetTotal rest (fun k => b ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)

/-- **Query bound of the whole fold** (events, not distinct cells). -/
theorem foldSites_combined_length : ∀ (sites : List (Cell × Side)) (b : Fin sites.length → Nat),
    (SiteReceipt.combined (foldSites R o sites b)).length ≤ budgetTotal sites b
  | [], _ => Nat.le_refl 0
  | s :: rest, b => by
    rw [foldSites_cons, SiteReceipt.combined_cons, List.length_append]
    show (traceCompanion R o ⟨s.1, s.2⟩ (b ⟨0, Nat.succ_pos _⟩)).transcript.length +
      (SiteReceipt.combined (foldSites R o rest (fun k => b ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩))).length ≤
      (b ⟨0, Nat.succ_pos _⟩ + 1) + budgetTotal rest (fun k => b ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)
    have h1 := traceCompanion_transcript_length R o ⟨s.1, s.2⟩ (b ⟨0, Nat.succ_pos _⟩)
    have h2 := foldSites_combined_length rest (fun k => b ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)
    omega

/-- **Recorded tiles at overlapping cells agree**, within one receipt or across receipts: every recorded
tile is the lookup tiling's tile at its cell. -/
theorem foldSites_tiles_agree (sites : List (Cell × Side)) (b : Fin sites.length → Nat) (rc rc' : SiteReceipt)
    (hrc : rc ∈ foldSites R o sites b) (hrc' : rc' ∈ foldSites R o sites b) (v v' : Visit)
    (hv : v ∈ rc.result.path) (hv' : v' ∈ rc'.result.path) (hcell : v.state.cell = v'.state.cell) :
    v.tile = v'.tile := by
  obtain ⟨_, hres, _⟩ := foldSites_mem R o sites b rc hrc
  obtain ⟨_, hres', _⟩ := foldSites_mem R o sites b rc' hrc'
  rw [hres] at hv
  rw [hres'] at hv'
  rw [traceCompanion_tile R o _ _ v hv, traceCompanion_tile R o _ _ v' hv', hcell]

/-- **Whole-fold finite-footprint determinism**: an oracle that returns the recorded answers on the recorded
questions of one execution gives the same receipts — equality derived through the successive fold steps. -/
theorem foldSites_det (o' : {c : Cell // ¬ R.Material c} → Rotor) :
    ∀ (sites : List (Cell × Side)) (b : Fin sites.length → Nat),
    (∀ q ∈ SiteReceipt.combined (foldSites R o sites b), q.AgreesRotor R o') →
    foldSites R o' sites b = foldSites R o sites b
  | [], _, _ => rfl
  | s :: rest, b, h => by
    rw [foldSites_cons, SiteReceipt.combined_cons] at h
    have hhead : ∀ q ∈ (traceCompanion R o ⟨s.1, s.2⟩ (b ⟨0, Nat.succ_pos _⟩)).transcript, q.AgreesRotor R o' :=
      fun q hq => h q (List.mem_append.mpr (Or.inl hq))
    have hrest : ∀ q ∈ SiteReceipt.combined (foldSites R o rest (fun k => b ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)),
        q.AgreesRotor R o' :=
      fun q hq => h q (List.mem_append.mpr (Or.inr hq))
    rw [foldSites_cons, foldSites_cons, traceCompanion_det R o o' _ _ hhead, foldSites_det o' rest _ hrest]

end Fold

/-! ## The node-(5) entry point: the site list of the reviewed prefix reconstruction -/

/-- The node-(5) site list: the sites of the reviewed prefix reconstruction. -/
noncomputable def siteListOf (R : StoredArcState) (D : List Cell) : List (Cell × Side) :=
  sitesOf R (reconstructGamma R D).path

/-- The node-(5) output: the prefix outcome when the prefix reconstruction did not close (nothing traced),
or the receipts. -/
inductive Node5Output where
  | prefixIncomplete (outcome : PrefixOutcome)
  | traced (receipts : List SiteReceipt)

/-- **Node (5)**: trace the complete site list of the closed prefix reconstruction; propagate any other prefix
outcome as a failure. The budgets are indexed by the site positions. -/
noncomputable def node5 (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) : Node5Output :=
  match (reconstructGamma R D).outcome with
  | .closed => .traced (foldSites R o (siteListOf R D) b)
  | .exhausted e => .prefixIncomplete (.exhausted e)
  | .offDomain e => .prefixIncomplete (.offDomain e)
  | .missingGeometry e => .prefixIncomplete (.missingGeometry e)

theorem node5_of_closed (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) (h : (reconstructGamma R D).outcome = .closed) :
    node5 R D o b = .traced (foldSites R o (siteListOf R D) b) := by
  unfold node5
  rw [h]

/-- A prefix reconstruction that did not close propagates as a failure: no site is traced. -/
theorem node5_of_not_closed (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) (h : (reconstructGamma R D).outcome ≠ .closed) :
    node5 R D o b = .prefixIncomplete (reconstructGamma R D).outcome := by
  unfold node5
  cases hout : (reconstructGamma R D).outcome with
  | closed => exact absurd hout h
  | exhausted e => rfl
  | offDomain e => rfl
  | missingGeometry e => rfl

theorem node5_traced_iff (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) (rs : List SiteReceipt) :
    node5 R D o b = .traced rs ↔ ((reconstructGamma R D).outcome = .closed ∧ rs = foldSites R o (siteListOf R D) b) := by
  constructor
  · intro h
    by_cases hc : (reconstructGamma R D).outcome = .closed
    · rw [node5_of_closed R D o b hc] at h
      cases h
      exact ⟨hc, rfl⟩
    · rw [node5_of_not_closed R D o b hc] at h
      cases h
  · rintro ⟨hc, rfl⟩
    exact node5_of_closed R D o b hc

end TurmiteLean.Parity
