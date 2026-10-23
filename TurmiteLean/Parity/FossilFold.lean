import TurmiteLean.Parity.FossilTracing

/-!
# The fold over the canonical site list for the lap-(i+3) fossils

The node-(9) input is a site list `sites : List (Cell × Side)` — in the pipeline, exactly the canonical sites
returned by the reviewed node-(8) output — with budgets by POSITION, `b : Fin sites.length → Nat`, so every
site receives its own budget and none is truncated or omitted. The receipt type and the aggregates are the
reviewed node-(5) ones, reused unchanged: `SiteReceipt` (site, budget, starting representative, result),
`SiteReceipt.arcs`, `SiteReceipt.combined`, `completedArcs` (the arcs of the CLOSED receipts), `allArcs` (every
recorded arc, with only its soundness guarantee), `dedupArcs` (membership preserved, no repeated entry),
`AllClosed` (the explicit completeness premise) and `budgetTotal`.

`foldFossils R D l o sites b` traces each site's representative `⟨x, u⟩` with its budget through the
T_{i+3} tracer `traceFossil R D l o` and keeps a receipt. Proved: alignment of list, sites, budgets and receipts
by position — the empty family included (`foldFossils_nil`, `foldFossils_length`, `foldFossils_sites`,
`foldFossils_getElem`, `foldFossils_fuel`); every receipt is the execution itself (`foldFossils_mem`) and every
site has a receipt (`foldFossils_site_covered`); the combined transcript is the ordered concatenation of the
receipts' transcripts (`foldFossils_combined_mem`); every question is a rotor question outside the original
material (`foldFossils_rotorOutside`, `foldFossils_lawful`); the event bound is the budgets plus one
normalisation event per site (`foldFossils_combined_length`: events, not distinct cells or components);
recorded tiles at overlapping cells agree within and across receipts (`foldFossils_tiles_agree`); the whole
fold is finite-footprint deterministic (`foldFossils_det`); and budgets transport along an equality of site
lists and bundles (`transportSites`, `foldFossils_transport`, `foldFossils_congr`). Several sites may lie on
one fossil curve: the fold traces each site independently and assumes no correspondence between sites and
components.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## Per-trace facts of the public tracer -/

section Trace
variable (R : StoredArcState) (D : List Cell) (l : List StoredArc) (o : {c : Cell // ¬ R.Material c} → Rotor)

theorem traceFossil_rotorOutside (p₀ : LatticeHalfEdge) (fuel : Nat) :
    ∀ q ∈ (traceFossil R D l o p₀ fuel).transcript, q.RotorOutside R := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact normalise3Q_rotorOutside R D l o p₀ q h
  · exact traverse3From_rotorOutside R D l o _ fuel _ [] q h

theorem traceFossil_lawful (p₀ : LatticeHalfEdge) (fuel : Nat) :
    ∀ q ∈ (traceFossil R D l o p₀ fuel).transcript, q.Lawful R :=
  fun q hq => Query.lawful_of_rotorOutside R q (traceFossil_rotorOutside R D l o p₀ fuel q hq)

/-- Recorded-geometry provenance of the public tracer: every recorded tile is the lookup tiling's tile. -/
theorem traceFossil_tile (p₀ : LatticeHalfEdge) (fuel : Nat) (v : Visit)
    (hv : v ∈ (traceFossil R D l o p₀ fuel).path) : v.tile = lookupTiling3 R D l o v.state.cell := by
  rcases traverse3From_tile R D l o _ fuel _ [] v hv with h | h
  · cases h
  · exact h

/-- At most `fuel` events in the traversal plus one for the normalisation. -/
theorem traceFossil_transcript_length (p₀ : LatticeHalfEdge) (fuel : Nat) :
    (traceFossil R D l o p₀ fuel).transcript.length ≤ fuel + 1 := by
  show ((normalise3Q R D l o p₀).2 ++ _).length ≤ _
  rw [List.length_append]
  have h1 := normalise3Q_length R D l o p₀
  obtain ⟨m, hm, _, h2⟩ := traverse3From_length R D l o (normalise3Q R D l o p₀).1 fuel (normalise3Q R D l o p₀).1 []
  omega

end Trace

section Fold
variable (R : StoredArcState) (D : List Cell) (l : List StoredArc) (o : {c : Cell // ¬ R.Material c} → Rotor)

/-- **The fold**: trace every site's representative with its own budget, in order. -/
noncomputable def foldFossils : (sites : List (Cell × Side)) → (Fin sites.length → Nat) → List SiteReceipt
  | [], _ => []
  | s :: rest, b =>
    ⟨s, b ⟨0, Nat.succ_pos _⟩, ⟨s.1, s.2⟩, traceFossil R D l o ⟨s.1, s.2⟩ (b ⟨0, Nat.succ_pos _⟩)⟩ ::
      foldFossils rest (fun k => b ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)

theorem foldFossils_nil (b : Fin ([] : List (Cell × Side)).length → Nat) : foldFossils R D l o [] b = [] := rfl

theorem foldFossils_cons (s : Cell × Side) (rest : List (Cell × Side)) (b : Fin (s :: rest).length → Nat) :
    foldFossils R D l o (s :: rest) b =
      ⟨s, b ⟨0, Nat.succ_pos _⟩, ⟨s.1, s.2⟩, traceFossil R D l o ⟨s.1, s.2⟩ (b ⟨0, Nat.succ_pos _⟩)⟩ ::
        foldFossils R D l o rest (fun k => b ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) := rfl

/-- One receipt per site. -/
theorem foldFossils_length : ∀ (sites : List (Cell × Side)) (b : Fin sites.length → Nat),
    (foldFossils R D l o sites b).length = sites.length
  | [], _ => rfl
  | s :: rest, b => by
    rw [foldFossils_cons, List.length_cons, foldFossils_length rest]
    rfl

/-- **Alignment**: the receipts list the sites in order, duplicates included. -/
theorem foldFossils_sites : ∀ (sites : List (Cell × Side)) (b : Fin sites.length → Nat),
    (foldFossils R D l o sites b).map (fun rc => rc.site) = sites
  | [], _ => rfl
  | s :: rest, b => by
    rw [foldFossils_cons, List.map_cons, foldFossils_sites rest]

/-- **Exact alignment by position**: the k-th receipt is the k-th site with the k-th budget. -/
theorem foldFossils_getElem : ∀ (sites : List (Cell × Side)) (b : Fin sites.length → Nat) (k : Nat)
    (hk : k < sites.length),
    (foldFossils R D l o sites b)[k]'(by rw [foldFossils_length]; exact hk) =
      ⟨sites[k], b ⟨k, hk⟩, ⟨sites[k].1, sites[k].2⟩, traceFossil R D l o ⟨sites[k].1, sites[k].2⟩ (b ⟨k, hk⟩)⟩
  | [], _, k, hk => absurd hk (Nat.not_lt_zero k)
  | _ :: _, _, 0, _ => rfl
  | _ :: rest, b, k + 1, hk =>
    foldFossils_getElem rest (fun k => b ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩) k (Nat.lt_of_succ_lt_succ hk)

theorem foldFossils_fuel (sites : List (Cell × Side)) (b : Fin sites.length → Nat) (k : Nat) (hk : k < sites.length) :
    ((foldFossils R D l o sites b)[k]'(by rw [foldFossils_length]; exact hk)).fuel = b ⟨k, hk⟩ := by
  rw [foldFossils_getElem]

/-- **Every receipt is the execution itself**: its start is its site's representative and its result is the
public trace of that start with its budget; its site is in the list. -/
theorem foldFossils_mem : ∀ (sites : List (Cell × Side)) (b : Fin sites.length → Nat) (rc : SiteReceipt),
    rc ∈ foldFossils R D l o sites b →
    rc.start = ⟨rc.site.1, rc.site.2⟩ ∧ rc.result = traceFossil R D l o rc.start rc.fuel ∧ rc.site ∈ sites
  | [], _, rc, h => by cases h
  | s :: rest, b, rc, h => by
    rw [foldFossils_cons] at h
    rcases List.mem_cons.mp h with h | h
    · subst h
      exact ⟨rfl, rfl, List.mem_cons_self ..⟩
    · obtain ⟨h1, h2, h3⟩ := foldFossils_mem rest _ rc h
      exact ⟨h1, h2, List.mem_cons_of_mem _ h3⟩

/-- Conversely every site in the list has a receipt. -/
theorem foldFossils_site_covered (sites : List (Cell × Side)) (b : Fin sites.length → Nat) (s : Cell × Side)
    (hs : s ∈ sites) : ∃ rc ∈ foldFossils R D l o sites b, rc.site = s := by
  have h := foldFossils_sites R D l o sites b
  rw [← h] at hs
  obtain ⟨rc, hrc, hrs⟩ := List.mem_map.mp hs
  exact ⟨rc, hrc, hrs⟩

theorem foldFossils_combined_mem (sites : List (Cell × Side)) (b : Fin sites.length → Nat) (q : Query) :
    q ∈ SiteReceipt.combined (foldFossils R D l o sites b) ↔ ∃ rc ∈ foldFossils R D l o sites b, q ∈ rc.result.transcript :=
  SiteReceipt.mem_combined _ q

/-- **Lawful access of the whole fold**: every question is a rotor question outside the old material. -/
theorem foldFossils_rotorOutside (sites : List (Cell × Side)) (b : Fin sites.length → Nat) :
    ∀ q ∈ SiteReceipt.combined (foldFossils R D l o sites b), q.RotorOutside R := by
  intro q hq
  obtain ⟨rc, hrc, hq'⟩ := (foldFossils_combined_mem R D l o sites b q).mp hq
  obtain ⟨_, hres, _⟩ := foldFossils_mem R D l o sites b rc hrc
  rw [hres] at hq'
  exact traceFossil_rotorOutside R D l o _ _ q hq'

theorem foldFossils_lawful (sites : List (Cell × Side)) (b : Fin sites.length → Nat) :
    ∀ q ∈ SiteReceipt.combined (foldFossils R D l o sites b), q.Lawful R :=
  fun q hq => Query.lawful_of_rotorOutside R q (foldFossils_rotorOutside R D l o sites b q hq)

/-- **Query bound of the whole fold** (events, not distinct cells). -/
theorem foldFossils_combined_length : ∀ (sites : List (Cell × Side)) (b : Fin sites.length → Nat),
    (SiteReceipt.combined (foldFossils R D l o sites b)).length ≤ budgetTotal sites b
  | [], _ => Nat.le_refl 0
  | s :: rest, b => by
    rw [foldFossils_cons, SiteReceipt.combined_cons, List.length_append]
    show (traceFossil R D l o ⟨s.1, s.2⟩ (b ⟨0, Nat.succ_pos _⟩)).transcript.length +
      (SiteReceipt.combined (foldFossils R D l o rest (fun k => b ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩))).length ≤
      (b ⟨0, Nat.succ_pos _⟩ + 1) + budgetTotal rest (fun k => b ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)
    have h1 := traceFossil_transcript_length R D l o ⟨s.1, s.2⟩ (b ⟨0, Nat.succ_pos _⟩)
    have h2 := foldFossils_combined_length rest (fun k => b ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)
    omega

/-- **Recorded tiles at overlapping cells agree**, within one receipt or across receipts: every recorded
tile is the lookup tiling's tile at its cell. -/
theorem foldFossils_tiles_agree (sites : List (Cell × Side)) (b : Fin sites.length → Nat) (rc rc' : SiteReceipt)
    (hrc : rc ∈ foldFossils R D l o sites b) (hrc' : rc' ∈ foldFossils R D l o sites b) (v v' : Visit)
    (hv : v ∈ rc.result.path) (hv' : v' ∈ rc'.result.path) (hcell : v.state.cell = v'.state.cell) :
    v.tile = v'.tile := by
  obtain ⟨_, hres, _⟩ := foldFossils_mem R D l o sites b rc hrc
  obtain ⟨_, hres', _⟩ := foldFossils_mem R D l o sites b rc' hrc'
  rw [hres] at hv
  rw [hres'] at hv'
  rw [traceFossil_tile R D l o _ _ v hv, traceFossil_tile R D l o _ _ v' hv', hcell]

/-- **Whole-fold finite-footprint determinism**: an oracle that returns the recorded answers on the recorded
questions of one execution gives the same receipts — equality derived through the successive fold steps. -/
theorem foldFossils_det (o' : {c : Cell // ¬ R.Material c} → Rotor) :
    ∀ (sites : List (Cell × Side)) (b : Fin sites.length → Nat),
    (∀ q ∈ SiteReceipt.combined (foldFossils R D l o sites b), q.AgreesRotor R o') →
    foldFossils R D l o' sites b = foldFossils R D l o sites b
  | [], _, _ => rfl
  | s :: rest, b, h => by
    rw [foldFossils_cons, SiteReceipt.combined_cons] at h
    have hhead : ∀ q ∈ (traceFossil R D l o ⟨s.1, s.2⟩ (b ⟨0, Nat.succ_pos _⟩)).transcript, q.AgreesRotor R o' :=
      fun q hq => h q (List.mem_append.mpr (Or.inl hq))
    have hrest : ∀ q ∈ SiteReceipt.combined (foldFossils R D l o rest (fun k => b ⟨k.1 + 1, Nat.succ_lt_succ k.2⟩)),
        q.AgreesRotor R o' :=
      fun q hq => h q (List.mem_append.mpr (Or.inr hq))
    rw [foldFossils_cons, foldFossils_cons, traceFossil_det R D l o o' _ _ hhead, foldFossils_det o' rest _ hrest]

end Fold

/-! ## Transport of position-indexed budgets -/

/-- Transport of budgets along an equality of site lists. -/
def transportSites {sites sites' : List (Cell × Side)} (h : sites' = sites) (b : Fin sites.length → Nat) :
    Fin sites'.length → Nat :=
  fun k => b (Fin.cast (congrArg List.length h) k)

theorem foldFossils_transport (R : StoredArcState) (D : List Cell) (l : List StoredArc)
    (o : {c : Cell // ¬ R.Material c} → Rotor) {sites sites' : List (Cell × Side)} (h : sites' = sites)
    (b : Fin sites.length → Nat) : foldFossils R D l o sites' (transportSites h b) = foldFossils R D l o sites b := by
  subst h
  rfl

/-- Transport along equal bundles and equal site lists. -/
theorem foldFossils_congr (R : StoredArcState) (D : List Cell) {l l' : List StoredArc}
    (o : {c : Cell // ¬ R.Material c} → Rotor) (hl : l' = l) {sites sites' : List (Cell × Side)} (hs : sites' = sites)
    (b : Fin sites.length → Nat) : foldFossils R D l' o sites' (transportSites hs b) = foldFossils R D l o sites b := by
  subst hl
  subst hs
  rfl

end TurmiteLean.Parity
