import TurmiteLean.Parity.ReplayTraversal
import TurmiteLean.Parity.CompanionFold

/-!
# The finite geometry bundle for Γ_{i+3} and the node-(6) pipeline

Node (6) of the frozen `M6_DEPENDENCY_GRAPH.md` traverses the T_{i+3} rotors on cells(Γ_{i+2}) ∪ cells(A_{i+2}) —
the T_{i+2} rotors there flipped on F_{i+2}. Everything it needs is already captured:

* `gamma3Bundle R D rs : List StoredArc` — the reconstructed Γ_{i+2} arcs (`reconstructedArcs`, node (1)) followed
  by the completed companion arcs of the node-(5) receipts (`completedArcs`, node (5)); the **carrier**
  `carrier l := dedup (l.map (·.cell))` is the duplicate-free cell list of a bundle (`mem_carrier`, `carrier_nodup`);
* `tileAt l x : Option Tile` — the captured T_{i+2} tile at `x`: the tile (`StoredArc.tile`) of the first arc of
  `l` at `x`, `none` off the carrier (`tileAt_none_iff`, `tileAt_isSome_iff`, `tileAt_mem_carrier`); a bundle is
  **compatible** when all its arcs at one cell carry one tile (`Compatible`), and then `tileAt` reads any of
  them (`tileAt_of_compatible`) and is invariant under membership-preserving changes of the list — duplicate
  removal included (`tileAt_ext`, `tileAt_dedupArcs`);
* `tile3 l F x := (tileAt l x).map (fun t => if F x then t.switch else t)` — the captured T_{i+3} tile: the
  T_{i+2} tile switched exactly on the supplied exchange set `F` (node (3)'s `ExchangedOf` in the pipeline);
  missing exactly off the carrier (`tile3_none_iff`, `tile3_some`); nothing else enters — no σ_{i+3} parity,
  no F_{i+3}, no decision answer, no target-state field;
* `gamma3Budget l := 2 * (carrier l).length` — the budget derived from the finite carrier (two directed
  states per cell); `replayGamma3 R D rs := replay (tile3 (gamma3Bundle R D rs) (ExchangedOf R (reconstructGamma
  R D).path)) axisEdge (gamma3Budget …)` — the replay of the next origin curve from the census `axisEdge`,
  with NO oracle argument and no lookup: the period of Γ_{i+3} is never an input;
* the outputs `replayArcs` (one stored arc per recorded visit, from the captured tile) and `passCount3` (one
  per recorded directed entry state, i.e. per traversed tile arc);
* the pipeline `node6 R D o b`: the prefix reconstruction must be closed (else `prefixIncomplete`), the
  node-(5) fold is run and every receipt must be closed (else `companionIncomplete rs` — partial companion
  geometry is never treated as the complete carrier), and only then the bundle is prepared and replayed
  (`replayed bundle rs result`). `node6Transcript` is the LEGACY potential companion-fold footprint — the
  questions the node-(5) fold would ask, whether or not the pipeline ran it; the exact executed transcript
  is `Node6Output.transcript` / `node6Executed` in `Gamma3Transcript.lean`, which agrees with it when the
  prefix reconstruction is closed and is empty on a prefix failure. The replay itself asks nothing.

Provenance: the semantic theorems of `Gamma3Coverage.lean` are stated for the receipts of the reviewed
node-(5) execution `foldSites R o (siteListOf R D) b` and for the pipeline — never for arbitrary receipts
tagged closed.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The captured tile table of a bundle -/

/-- The captured tile at `x`: the tile of the first arc at `x`, `none` when no arc is at `x`. -/
def tileAt : List StoredArc → Cell → Option Tile
  | [], _ => none
  | a :: l, x => if a.cell = x then some a.tile else tileAt l x

theorem tileAt_nil (x : Cell) : tileAt [] x = none := rfl

theorem tileAt_cons_eq (a : StoredArc) (l : List StoredArc) (x : Cell) (h : a.cell = x) :
    tileAt (a :: l) x = some a.tile := by
  simp only [tileAt, h, ↓reduceIte]

theorem tileAt_cons_ne (a : StoredArc) (l : List StoredArc) (x : Cell) (h : ¬ a.cell = x) :
    tileAt (a :: l) x = tileAt l x := by
  simp only [tileAt, h, ↓reduceIte]

theorem tileAt_none_iff : ∀ (l : List StoredArc) (x : Cell), tileAt l x = none ↔ ∀ a ∈ l, a.cell ≠ x
  | [], x => by
    rw [tileAt_nil]
    exact ⟨fun _ a h => (by cases h), fun _ => rfl⟩
  | a :: l, x => by
    by_cases h : a.cell = x
    · rw [tileAt_cons_eq a l x h]
      constructor
      · intro h'; cases h'
      · intro h'; exact absurd h (h' a (List.mem_cons_self ..))
    · rw [tileAt_cons_ne a l x h, tileAt_none_iff l x]
      constructor
      · intro h' b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact h
        · exact h' b hb
      · intro h' b hb
        exact h' b (List.mem_cons_of_mem _ hb)

theorem tileAt_some : ∀ (l : List StoredArc) (x : Cell) (t : Tile), tileAt l x = some t →
    ∃ a ∈ l, a.cell = x ∧ a.tile = t
  | [], x, t, h => by
    rw [tileAt_nil] at h
    cases h
  | a :: l, x, t, h => by
    by_cases hx : a.cell = x
    · rw [tileAt_cons_eq a l x hx] at h
      exact ⟨a, List.mem_cons_self .., hx, Option.some.inj h⟩
    · rw [tileAt_cons_ne a l x hx] at h
      obtain ⟨b, hb, hbx, hbt⟩ := tileAt_some l x t h
      exact ⟨b, List.mem_cons_of_mem _ hb, hbx, hbt⟩

theorem tileAt_isSome_iff (l : List StoredArc) (x : Cell) : (tileAt l x).isSome = true ↔ ∃ a ∈ l, a.cell = x := by
  constructor
  · intro h
    obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨a, ha, hax, _⟩ := tileAt_some l x t ht
    exact ⟨a, ha, hax⟩
  · rintro ⟨a, ha, hax⟩
    cases ht : tileAt l x with
    | none => exact absurd hax ((tileAt_none_iff l x).mp ht a ha)
    | some t => rfl

/-- A bundle is compatible when all its arcs at one cell carry one tile. -/
def Compatible (l : List StoredArc) : Prop := ∀ a ∈ l, ∀ a' ∈ l, a.cell = a'.cell → a.tile = a'.tile

/-- In a compatible bundle the captured tile at a cell is the tile of ANY arc there. -/
theorem tileAt_of_compatible (l : List StoredArc) (hc : Compatible l) (a : StoredArc) (ha : a ∈ l) :
    tileAt l a.cell = some a.tile := by
  cases ht : tileAt l a.cell with
  | none => exact absurd rfl ((tileAt_none_iff l a.cell).mp ht a ha)
  | some t =>
    obtain ⟨b, hb, hbx, hbt⟩ := tileAt_some l a.cell t ht
    rw [← hbt, hc b hb a ha hbx]

/-- **Invariance**: membership-equivalent compatible bundles capture the same tiles. -/
theorem tileAt_ext (l l' : List StoredArc) (hc' : Compatible l') (hmem : ∀ a, a ∈ l ↔ a ∈ l') (x : Cell) :
    tileAt l x = tileAt l' x := by
  cases ht : tileAt l x with
  | none =>
    have h := (tileAt_none_iff l x).mp ht
    exact ((tileAt_none_iff l' x).mpr (fun a ha => h a ((hmem a).mpr ha))).symm
  | some t =>
    obtain ⟨a, ha, hax, hat⟩ := tileAt_some l x t ht
    rw [← hax, ← hat]
    exact (tileAt_of_compatible l' hc' a ((hmem a).mp ha)).symm

theorem compatible_of_mem_iff (l l' : List StoredArc) (hc : Compatible l) (hmem : ∀ a, a ∈ l ↔ a ∈ l') :
    Compatible l' :=
  fun a ha a' ha' h => hc a ((hmem a).mpr ha) a' ((hmem a').mpr ha') h

theorem compatible_dedupArcs (l : List StoredArc) (hc : Compatible l) : Compatible (dedupArcs l) :=
  compatible_of_mem_iff l (dedupArcs l) hc (fun a => (mem_dedupArcs l a).symm)

/-- Duplicate removal does not change the captured tiles of a compatible bundle. -/
theorem tileAt_dedupArcs (l : List StoredArc) (hc : Compatible l) (x : Cell) : tileAt (dedupArcs l) x = tileAt l x :=
  tileAt_ext (dedupArcs l) l hc (fun a => mem_dedupArcs l a) x

/-! ## The carrier -/

/-- The duplicate-free cells of a bundle. -/
def carrier (l : List StoredArc) : List Cell := dedup (l.map (fun a => a.cell))

theorem mem_carrier (l : List StoredArc) (x : Cell) : x ∈ carrier l ↔ ∃ a ∈ l, a.cell = x := by
  unfold carrier
  rw [mem_dedup, List.mem_map]

theorem carrier_nodup (l : List StoredArc) : (carrier l).Nodup := dedup_nodup _

theorem tileAt_mem_carrier (l : List StoredArc) (x : Cell) : (tileAt l x).isSome = true ↔ x ∈ carrier l := by
  rw [tileAt_isSome_iff, mem_carrier]

theorem tileAt_none_of_not_carrier (l : List StoredArc) (x : Cell) (h : x ∉ carrier l) : tileAt l x = none := by
  cases ht : tileAt l x with
  | none => rfl
  | some t =>
    exfalso
    apply h
    rw [← tileAt_mem_carrier, ht]
    rfl

theorem mem_carrier_append (l l' : List StoredArc) (x : Cell) : x ∈ carrier (l ++ l') ↔ x ∈ carrier l ∨ x ∈ carrier l' := by
  rw [mem_carrier, mem_carrier, mem_carrier]
  constructor
  · rintro ⟨a, ha, hax⟩
    rcases List.mem_append.mp ha with h | h
    · exact Or.inl ⟨a, h, hax⟩
    · exact Or.inr ⟨a, h, hax⟩
  · rintro (⟨a, ha, hax⟩ | ⟨a, ha, hax⟩)
    · exact ⟨a, List.mem_append.mpr (Or.inl ha), hax⟩
    · exact ⟨a, List.mem_append.mpr (Or.inr ha), hax⟩

/-! ## The captured T_{i+3} table: switch exactly on the supplied exchange set -/

/-- The captured T_{i+3} tile at `x`: the captured T_{i+2} tile switched iff `F x`. -/
noncomputable def tile3 (l : List StoredArc) (F : Cell → Prop) (x : Cell) : Option Tile :=
  (tileAt l x).map (fun t => if F x then t.switch else t)

theorem tile3_none_iff (l : List StoredArc) (F : Cell → Prop) (x : Cell) : tile3 l F x = none ↔ x ∉ carrier l := by
  unfold tile3
  rw [← tileAt_mem_carrier]
  cases tileAt l x with
  | none => simp
  | some t => simp

theorem tile3_some (l : List StoredArc) (F : Cell → Prop) (x : Cell) (t : Tile) (h : tileAt l x = some t) :
    tile3 l F x = some (if F x then t.switch else t) := by
  simp only [tile3, h, Option.map_some]

theorem tile3_ext (l l' : List StoredArc) (F : Cell → Prop) (hl : ∀ x, tileAt l x = tileAt l' x) (x : Cell) :
    tile3 l F x = tile3 l' F x := by
  unfold tile3
  rw [hl x]

/-! ## The bundle, the budget and the replay -/

/-- The captured T_{i+2} geometry for node (6): the reconstructed Γ_{i+2} arcs and the completed companion arcs. -/
noncomputable def gamma3Bundle (R : StoredArcState) (D : List Cell) (rs : List SiteReceipt) : List StoredArc :=
  reconstructedArcs R (reconstructGamma R D).path ++ completedArcs rs

/-- The carrier-derived budget: two directed states per carrier cell. -/
def gamma3Budget (l : List StoredArc) : Nat := 2 * (carrier l).length

/-- The reconstructed exchange set F_{i+2} (node (3)), as supplied to the switch. -/
noncomputable def exchangeSet2 (R : StoredArcState) (D : List Cell) : Cell → Prop :=
  ExchangedOf R (reconstructGamma R D).path

/-- **The replay of Γ_{i+3}**: from the census `axisEdge` over the captured T_{i+3} table with the carrier-derived
budget — no record, no oracle, no lookup, no period. -/
noncomputable def replayGamma3 (R : StoredArcState) (D : List Cell) (rs : List SiteReceipt) : ReplayResult :=
  replay (tile3 (gamma3Bundle R D rs) (exchangeSet2 R D)) axisEdge (gamma3Budget (gamma3Bundle R D rs))

/-- The registered arcs of a replay, from the captured tiles. -/
def replayArcs (r : ReplayResult) : List StoredArc := r.path.map Visit.arc

/-- One visit per recorded directed entry state (one per traversed tile arc; a doubly passed cell counts two). -/
def passCount3 (r : ReplayResult) (x : Cell) : Nat := r.path.countP (fun v => decide (v.state.cell = x))

theorem mem_replayArcs (r : ReplayResult) (a : StoredArc) : a ∈ replayArcs r ↔ ∃ v ∈ r.path, a = v.arc := by
  unfold replayArcs
  rw [List.mem_map]
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩
  · rintro ⟨v, hv, rfl⟩
    exact ⟨v, hv, rfl⟩

/-! ## The pipeline -/

/-- The node-(6) output. -/
inductive Node6Output where
  /-- The prefix reconstruction did not close: nothing traced, nothing prepared. -/
  | prefixIncomplete (outcome : PrefixOutcome)
  /-- Some node-(5) receipt is not closed: the companion geometry is partial, nothing is prepared. -/
  | companionIncomplete (receipts : List SiteReceipt)
  /-- The bundle was prepared from the complete node-(5) geometry and replayed. -/
  | replayed (bundle : List StoredArc) (receipts : List SiteReceipt) (result : ReplayResult)

/-- Every receipt closed, decided on the receipts. -/
def allClosedB (rs : List SiteReceipt) : Bool := rs.all (fun rc => rc.result.outcome.isClosed)

theorem allClosedB_iff (rs : List SiteReceipt) : allClosedB rs = true ↔ AllClosed rs := by
  unfold allClosedB AllClosed
  rw [List.all_eq_true]
  constructor
  · intro h rc hrc
    exact (CompOutcome.isClosed_iff _).mp (h rc hrc)
  · intro h rc hrc
    exact (CompOutcome.isClosed_iff _).mpr (h rc hrc)

/-- **Node (6)**: run node (5) on the closed prefix reconstruction, require every receipt closed, prepare the
bundle and replay. -/
noncomputable def node6 (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) : Node6Output :=
  match (reconstructGamma R D).outcome with
  | .closed =>
    if allClosedB (foldSites R o (siteListOf R D) b) then
      .replayed (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) (foldSites R o (siteListOf R D) b)
        (replayGamma3 R D (foldSites R o (siteListOf R D) b))
    else .companionIncomplete (foldSites R o (siteListOf R D) b)
  | .exhausted e => .prefixIncomplete (.exhausted e)
  | .offDomain e => .prefixIncomplete (.offDomain e)
  | .missingGeometry e => .prefixIncomplete (.missingGeometry e)

/-- The LEGACY potential companion-fold footprint: the node-(5) combined transcript of the fold `foldSites R o
(siteListOf R D) b`, whether or not the pipeline ran that fold. It agrees with the executed pipeline transcript
(`node6Executed`, `Gamma3Transcript.lean`) when the prefix reconstruction is closed; on a prefix failure the
pipeline traces nothing and its executed transcript is empty, which this footprint does not describe. -/
noncomputable def node6Transcript (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) : List Query :=
  SiteReceipt.combined (foldSites R o (siteListOf R D) b)

theorem node6_of_not_closed (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) (h : (reconstructGamma R D).outcome ≠ .closed) :
    node6 R D o b = .prefixIncomplete (reconstructGamma R D).outcome := by
  unfold node6
  cases hout : (reconstructGamma R D).outcome with
  | closed => exact absurd hout h
  | exhausted e => rfl
  | offDomain e => rfl
  | missingGeometry e => rfl

theorem node6_of_closed_incomplete (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) (h : (reconstructGamma R D).outcome = .closed)
    (hrs : ¬ AllClosed (foldSites R o (siteListOf R D) b)) :
    node6 R D o b = .companionIncomplete (foldSites R o (siteListOf R D) b) := by
  have hb : allClosedB (foldSites R o (siteListOf R D) b) = false := by
    cases hc : allClosedB (foldSites R o (siteListOf R D) b)
    · rfl
    · exact absurd ((allClosedB_iff _).mp hc) hrs
  unfold node6
  rw [h]
  simp only [hb, Bool.false_eq_true, ↓reduceIte]

theorem node6_of_closed_complete (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) (h : (reconstructGamma R D).outcome = .closed)
    (hrs : AllClosed (foldSites R o (siteListOf R D) b)) :
    node6 R D o b = .replayed (gamma3Bundle R D (foldSites R o (siteListOf R D) b)) (foldSites R o (siteListOf R D) b)
      (replayGamma3 R D (foldSites R o (siteListOf R D) b)) := by
  have hb : allClosedB (foldSites R o (siteListOf R D) b) = true := (allClosedB_iff _).mpr hrs
  unfold node6
  rw [h]
  simp only [hb, ↓reduceIte]

/-- A replayed output comes only from a closed prefix with every receipt closed, and its data are the
pipeline's own. -/
theorem node6_replayed_iff (R : StoredArcState) (D : List Cell) (o : {c : Cell // ¬ R.Material c} → Rotor)
    (b : Fin (siteListOf R D).length → Nat) (l : List StoredArc) (rs : List SiteReceipt) (r : ReplayResult) :
    node6 R D o b = .replayed l rs r ↔
      ((reconstructGamma R D).outcome = .closed ∧ AllClosed (foldSites R o (siteListOf R D) b) ∧
        rs = foldSites R o (siteListOf R D) b ∧ l = gamma3Bundle R D rs ∧ r = replayGamma3 R D rs) := by
  constructor
  · intro h
    by_cases hc : (reconstructGamma R D).outcome = .closed
    · by_cases hall : AllClosed (foldSites R o (siteListOf R D) b)
      · rw [node6_of_closed_complete R D o b hc hall] at h
        cases h
        exact ⟨hc, hall, rfl, rfl, rfl⟩
      · rw [node6_of_closed_incomplete R D o b hc hall] at h
        cases h
    · rw [node6_of_not_closed R D o b hc] at h
      cases h
  · rintro ⟨hc, hall, rfl, rfl, rfl⟩
    exact node6_of_closed_complete R D o b hc hall

end TurmiteLean.Parity
