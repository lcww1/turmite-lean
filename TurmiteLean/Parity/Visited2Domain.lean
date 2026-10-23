import TurmiteLean.Parity.Node9Pipeline

/-!
# The exact finite target domain dom(N_{i+2}) from captured data

Node (10) recovers the visitedness on dom(N_{i+2}) = K2_{i+2} ∪ its 4-neighbours, with
K2_{i+2} = cells(Γ_{i+2}) ∪ cells(Γ_{i+3}) ∪ cells(Φ_{i+2}). The domain is constructed from captured data only —
no placeholder record with invented parity fields:

* `pathCells path` — the duplicate-free cells of a recorded path; for the reconstructed prefix
  `(reconstructGamma R D).path` these are cells(Γ_{i+2});
* `replayCells r` (node (8)) — the duplicate-free cells of the captured Γ_{i+3} replay;
* `carrier (completedArcs rs9)` (node (6)/(9)) — the duplicate-free cells of the completed fossil arcs;
* `k2Carrier R D r rs9` — their duplicate-free union; `nDomainList R D r rs9` — the carrier extended by ALL
  four lattice neighbours of every carrier cell (`neighbours`, `sides`), duplicate-free.

Proved for arbitrary data: finite membership specifications and provenance (`mem_pathCells`, `mem_k2Carrier`,
`mem_nDomainList`), duplicate-freedom (`k2Carrier_nodup`, `nDomainList_nodup`), complete neighbour coverage
(`neighbour_mem_nDomainList`: every neighbour of every carrier cell is in the domain, whether or not it lies on
the carrier or on the original material — the boundary is included), and the reversal of neighbour directions
that matches the existing `NDomain`/`ObsN` form (`neighbour_opposite`, `mem_nDomainList_rev`: a cell is in the
domain iff it is a carrier cell or one of ITS neighbours is).

At an actual return (realisation, block alignment, presentation, correct rotor oracle, completed companion
fold) with a sound and complete site list whose fossil traces all closed: the carrier is exactly K2_{i+2}
(`k2Carrier_iff`, through the existing `K2_iff` characterisation) and the domain is exactly `NDomain σ₀ (i+2)`
(`nDomainList_iff`). The domain equality is derived, never assumed.
-/

namespace TurmiteLean.Parity
open Classical

/-- The duplicate-free cells of a recorded path. -/
def pathCells (path : List LatticeHalfEdge) : List Cell := dedup (path.map (fun e => e.cell))

theorem mem_pathCells (path : List LatticeHalfEdge) (x : Cell) : x ∈ pathCells path ↔ ∃ e ∈ path, e.cell = x := by
  unfold pathCells
  rw [mem_dedup, List.mem_map]

theorem pathCells_nodup (path : List LatticeHalfEdge) : (pathCells path).Nodup := dedup_nodup _

/-- The captured K2_{i+2} carrier: cells(Γ_{i+2}) from the reconstructed prefix, cells(Γ_{i+3}) from the captured
replay, cells(Φ_{i+2}) from the completed fossil arcs; duplicate-free. -/
noncomputable def k2Carrier (R : StoredArcState) (D : List Cell) (r : ReplayResult) (rs9 : List SiteReceipt) : List Cell :=
  dedup (pathCells (reconstructGamma R D).path ++ replayCells r ++ carrier (completedArcs rs9))

theorem mem_k2Carrier (R : StoredArcState) (D : List Cell) (r : ReplayResult) (rs9 : List SiteReceipt) (x : Cell) :
    x ∈ k2Carrier R D r rs9 ↔
      ((∃ e ∈ (reconstructGamma R D).path, e.cell = x) ∨ 0 < passCount3 r x ∨ ∃ a ∈ completedArcs rs9, a.cell = x) := by
  unfold k2Carrier
  rw [mem_dedup, List.mem_append, List.mem_append, mem_pathCells, mem_replayCells_iff_count, mem_carrier]
  exact or_assoc

theorem k2Carrier_nodup (R : StoredArcState) (D : List Cell) (r : ReplayResult) (rs9 : List SiteReceipt) :
    (k2Carrier R D r rs9).Nodup := dedup_nodup _

/-- The four lattice sides. -/
def sides : List Side := [.north, .east, .south, .west]

theorem mem_sides (s : Side) : s ∈ sides := by
  cases s <;> decide

/-- The four lattice neighbours of a cell. -/
def neighbours (x : Cell) : List Cell := sides.map (neighbour x)

theorem mem_neighbours (x u : Cell) : u ∈ neighbours x ↔ ∃ s, u = neighbour x s := by
  unfold neighbours
  rw [List.mem_map]
  constructor
  · rintro ⟨s, _, rfl⟩
    exact ⟨s, rfl⟩
  · rintro ⟨s, rfl⟩
    exact ⟨s, mem_sides s, rfl⟩

/-- **Reversal of neighbour directions**: the opposite-side neighbour of a neighbour is the cell itself. -/
theorem neighbour_opposite (x : Cell) (s : Side) : neighbour (neighbour x s) s.opposite = x :=
  congrArg HalfEdge.cell (cross_involutive ⟨x, s⟩)

/-- The target domain dom(N_{i+2}) from captured data: the carrier and all its 4-neighbours, duplicate-free. -/
noncomputable def nDomainList (R : StoredArcState) (D : List Cell) (r : ReplayResult) (rs9 : List SiteReceipt) : List Cell :=
  dedup (k2Carrier R D r rs9 ++ (k2Carrier R D r rs9).flatMap neighbours)

section Domain
variable (R : StoredArcState) (D : List Cell) (r : ReplayResult) (rs9 : List SiteReceipt)

theorem mem_nDomainList (u : Cell) :
    u ∈ nDomainList R D r rs9 ↔ (u ∈ k2Carrier R D r rs9 ∨ ∃ x ∈ k2Carrier R D r rs9, ∃ s, u = neighbour x s) := by
  unfold nDomainList
  rw [mem_dedup, List.mem_append, List.mem_flatMap]
  constructor
  · rintro (h | ⟨x, hx, hu⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, hx, (mem_neighbours x u).mp hu⟩
  · rintro (h | ⟨x, hx, s, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, hx, (mem_neighbours x _).mpr ⟨s, rfl⟩⟩

theorem nDomainList_nodup : (nDomainList R D r rs9).Nodup := dedup_nodup _

theorem carrier_subset_nDomainList (x : Cell) (h : x ∈ k2Carrier R D r rs9) : x ∈ nDomainList R D r rs9 :=
  (mem_nDomainList R D r rs9 x).mpr (Or.inl h)

/-- **Complete neighbour coverage**: every 4-neighbour of every carrier cell is in the domain — the boundary is
included whether or not it lies on the carrier or on the original material. -/
theorem neighbour_mem_nDomainList (x : Cell) (hx : x ∈ k2Carrier R D r rs9) (s : Side) :
    neighbour x s ∈ nDomainList R D r rs9 :=
  (mem_nDomainList R D r rs9 _).mpr (Or.inr ⟨x, hx, s, rfl⟩)

/-- The domain in the form of the existing `NDomain`/`ObsN` definitions (neighbour directions reversed): a cell
is in the domain iff it is a carrier cell or one of ITS neighbours is. -/
theorem mem_nDomainList_rev (u : Cell) :
    u ∈ nDomainList R D r rs9 ↔ (u ∈ k2Carrier R D r rs9 ∨ ∃ s, neighbour u s ∈ k2Carrier R D r rs9) := by
  rw [mem_nDomainList]
  constructor
  · rintro (h | ⟨x, hx, s, rfl⟩)
    · exact Or.inl h
    · refine Or.inr ⟨s.opposite, ?_⟩
      rw [neighbour_opposite]
      exact hx
  · rintro (h | ⟨s, hs⟩)
    · exact Or.inl h
    · exact Or.inr ⟨neighbour u s, hs, s.opposite, (neighbour_opposite u s).symm⟩

end Domain

/-! ## At an actual return: the carrier is K2_{i+2} and the domain is dom(N_{i+2}) -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- cells(Γ_{i+2}) from the reconstructed prefix (every curve cell carries an entry half-edge). -/
theorem pathCells_gamma2 (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D) (x : Cell) :
    (∃ e ∈ (reconstructGamma R D).path, e.cell = x) ↔ GammaCells σ₀ (i + 2) x := by
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨_, hon⟩ := (reconstruct_mem hR hb hD e).mp he
    exact ⟨e.side, hon⟩
  · rintro ⟨s, hs⟩
    refine ⟨⟨x, arcEntry (oddColour x) (tiling (lapIter (i + 2) σ₀) x) s⟩, ?_, rfl⟩
    exact (reconstruct_mem hR hb hD _).mpr
      ⟨by rw [isEntry_eq']; exact arcEntry_entry _ _ s, (onGamma_arcEntry _ x s).mpr hs⟩

/-- cells(Γ_{i+3}) from the captured replay. -/
theorem replayCells_gamma3 (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (x : Cell) :
    0 < passCount3 (replayGamma3 R D (foldSites R o (siteListOf R D) b)) x ↔ GammaCells σ₀ (i + 3) x := by
  rw [passCount3_eq hR hb hD o ho b hall x]
  exact (gammaCell_iff _ x).symm

/-- cells(Φ_{i+2}) from the completed fossil arcs (sound and complete sites, every trace closed). -/
theorem fossilCells_attached (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites)
    (hc : SitesComplete σ₀ (i + 3) sites) (b9 : Fin sites.length → Nat)
    (hall9 : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)) (x : Cell) :
    (∃ a ∈ completedArcs (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9), a.cell = x) ↔
      AttachedCells σ₀ (i + 3) x := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨s, hs', _⟩ := (completedArcs3_iff hR hb hD o ho b sites hs hc b9 hall9 a).mp ha
    exact ⟨s, hs'⟩
  · rintro ⟨s, hs'⟩
    exact ⟨⟨x, (tiling (lapIter (i + 3) σ₀) x).corner s⟩,
      (completedArcs3_iff hR hb hD o ho b sites hs hc b9 hall9 _).mpr ⟨s, hs', rfl⟩, rfl⟩

/-- **The carrier is exactly K2_{i+2}** = cells(Γ_{i+2}) ∪ cells(Γ_{i+3}) ∪ cells(Φ_{i+2}). -/
theorem k2Carrier_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites) (hc : SitesComplete σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat)
    (hall9 : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)) (x : Cell) :
    x ∈ k2Carrier R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) ↔ K2 σ₀ (i + 2) x := by
  rw [mem_k2Carrier, pathCells_gamma2 hR hb hD x, replayCells_gamma3 hR hb hD o ho b hall x,
    fossilCells_attached hR hb hD o ho b sites hs hc b9 hall9 x]
  exact (K2_iff σ₀ (i + 2) x).symm

/-- **The domain is exactly dom(N_{i+2})** = `NDomain σ₀ (i+2)`: K2_{i+2} and its 4-neighbours. -/
theorem nDomainList_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b))
    (sites : List (Cell × Side)) (hs : SitesSound σ₀ (i + 3) sites) (hc : SitesComplete σ₀ (i + 3) sites)
    (b9 : Fin sites.length → Nat)
    (hall9 : AllClosed (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9)) (u : Cell) :
    u ∈ nDomainList R D (replayGamma3 R D (foldSites R o (siteListOf R D) b))
        (foldFossils R D (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) o sites b9) ↔ NDomain σ₀ (i + 2) u := by
  rw [mem_nDomainList_rev]
  unfold NDomain
  constructor
  · rintro (h | ⟨s, hs'⟩)
    · exact Or.inl ((k2Carrier_iff hR hb hD o ho b hall sites hs hc b9 hall9 u).mp h)
    · exact Or.inr ⟨s, (k2Carrier_iff hR hb hD o ho b hall sites hs hc b9 hall9 _).mp hs'⟩
  · rintro (h | ⟨s, hs'⟩)
    · exact Or.inl ((k2Carrier_iff hR hb hD o ho b hall sites hs hc b9 hall9 u).mpr h)
    · exact Or.inr ⟨s, (k2Carrier_iff hR hb hD o ho b hall sites hs hc b9 hall9 _).mpr hs'⟩

end Actual

end TurmiteLean.Parity
