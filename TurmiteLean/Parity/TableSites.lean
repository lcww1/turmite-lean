import TurmiteLean.Parity.TableLap
import TurmiteLean.Parity.PrefixOutputs
import TurmiteLean.Parity.Companions
import TurmiteLean.Parity.Anchors

/-!
# Effective companion tracing, item 1: canonical attachment sites from the captured origin geometry

Item 1 of the m6-companion-tracing commission (effective companion tracing and fossil Π-domain generation from finite
symbol data). The adopted M2 construction is continued within its recorded scope; everything is defined and proved
symbolically: no trajectory or concrete candidate is evaluated, and no synthetic witness, Golly run, extraction
or validation rerun is involved.

* `traceStates r`: the recorded directed states of a result (newest first).
* `tableSites F r`: for every recorded state whose cell has computed pass count 1 and a positive computed exchange
  decision (`tableExchanged`), the cell with `otherEntry` of the recorded side: the entry side of the cell's OTHER
  arc, selected from the recorded origin-curve entry. Only computed counts, the decoded symbols (through
  `tableExchanged`), exchange decisions and captured visits enter; no semantic incidence or connectivity is decided.
* For ANY recorded result: exact membership and provenance (`mem_tableSites`), entry orientation
  (`tableSites_entry`), count one and a positive decision (`tableSites_count_one`, `tableSites_exchanged`), coverage
  of every singly passed cell with a positive decision (`tableSites_covers`), exactly one representative per
  attachment CELL (`tableSites_cells_nodup`, `tableSites_unique_cell`, `tableSites_nodup`), and extensionality in the
  decoded field (`tableSites_ext`).
* For a CLOSED origin trace of F (σ = `tableSymbols F`): soundness, every generated representative is an entry
  half-edge satisfying `AttachedAt σ` (`tableSites_sound`, `tableSites_sound_entry`); completeness up to the tile
  mate, every semantic attachment site is represented (`tableSites_complete`); component independence, the
  represented component does not depend on which half-edge of the other arc names the attachment
  (`tableSites_component`, `tableSites_component_independent`); the attached companions are exactly the components
  of the listed representatives (`tableSites_onCompanion_iff`); no site iff no attachment (`tableSites_nil_iff`).

Uniqueness is by attachment CELL, not by component: one companion may have several attachment sites (the reviewed
reading of `Companions.lean`); nothing here identifies components.
-/

namespace TurmiteLean.Parity

/-! ## Item 1: canonical attachment sites from the captured origin geometry -/

/-- The recorded directed states of a result (newest first). -/
def traceStates (r : ReplayResult) : List LatticeHalfEdge := r.path.map Visit.state

/-- **The canonical attachment sites of an origin trace**: for each recorded state whose cell is passed exactly once
and whose exchange decision is positive, the cell with the entry representative of its OTHER arc — the other member
of the entry pair, taken from the recorded origin-curve entry side (`otherEntry`). -/
def tableSites (F : SymbolTable) (r : ReplayResult) : List (Cell × Side) :=
  ((traceStates r).filter (fun s => decide (tracePassCount r s.cell = 1) && tableExchanged F r s.cell)).map
    (fun s => (s.cell, otherEntry s.cell s.side))

theorem mem_traceStates (r : ReplayResult) (e : LatticeHalfEdge) :
    e ∈ traceStates r ↔ ∃ v ∈ r.path, v.state = e := by
  show e ∈ r.path.map Visit.state ↔ _
  rw [List.mem_map]

/-- **Exact membership and provenance** of a site. -/
theorem mem_tableSites (F : SymbolTable) (r : ReplayResult) (x : Cell) (u : Side) :
    (x, u) ∈ tableSites F r ↔
      ∃ s ∈ traceStates r, s.cell = x ∧ tracePassCount r x = 1 ∧ tableExchanged F r x = true ∧
        u = otherEntry x s.side := by
  show (x, u) ∈ ((traceStates r).filter
      (fun s => decide (tracePassCount r s.cell = 1) && tableExchanged F r s.cell)).map
    (fun s => (s.cell, otherEntry s.cell s.side)) ↔ _
  rw [List.mem_map]
  constructor
  · rintro ⟨s, hs, hxu⟩
    obtain ⟨hmem, hp⟩ := List.mem_filter.mp hs
    rw [Bool.and_eq_true, decide_eq_true_iff] at hp
    have hx : s.cell = x := (Prod.mk.inj hxu).1
    have hu : otherEntry s.cell s.side = u := (Prod.mk.inj hxu).2
    subst hx
    exact ⟨s, hmem, rfl, hp.1, hp.2, hu.symm⟩
  · rintro ⟨s, hs, rfl, h1, hx, rfl⟩
    refine ⟨s, List.mem_filter.mpr ⟨hs, ?_⟩, rfl⟩
    rw [Bool.and_eq_true, decide_eq_true_iff]
    exact ⟨h1, hx⟩

/-- **Entry orientation**: every site representative is an entry half-edge. -/
theorem tableSites_entry (F : SymbolTable) (r : ReplayResult) (x : Cell) (u : Side) (h : (x, u) ∈ tableSites F r) :
    TruchetOrientation.isEntry (⟨x, u⟩ : LatticeHalfEdge) = true := by
  obtain ⟨s, _, _, _, _, rfl⟩ := (mem_tableSites F r x u).mp h
  rw [isEntry_eq']
  exact otherEntry_entry x s.side

/-- Every site cell is passed exactly once by the recorded trace. -/
theorem tableSites_count_one (F : SymbolTable) (r : ReplayResult) (x : Cell) (u : Side)
    (h : (x, u) ∈ tableSites F r) : tracePassCount r x = 1 := by
  obtain ⟨_, _, _, h1, _, _⟩ := (mem_tableSites F r x u).mp h
  exact h1

/-- Every site cell carries a positive exchange decision. -/
theorem tableSites_exchanged (F : SymbolTable) (r : ReplayResult) (x : Cell) (u : Side)
    (h : (x, u) ∈ tableSites F r) : tableExchanged F r x = true := by
  obtain ⟨_, _, _, _, hx, _⟩ := (mem_tableSites F r x u).mp h
  exact hx

/-- Conversely every singly passed cell with a positive exchange decision has a site. -/
theorem tableSites_covers (F : SymbolTable) (r : ReplayResult) (x : Cell) (h1 : tracePassCount r x = 1)
    (hx : tableExchanged F r x = true) : ∃ u, (x, u) ∈ tableSites F r := by
  obtain ⟨v, hv, hvx⟩ := (tracePassCount_pos_iff r x).mp (by omega)
  exact ⟨otherEntry x v.state.side,
    (mem_tableSites F r x _).mpr ⟨v.state, (mem_traceStates r _).mpr ⟨v, hv, rfl⟩, hvx, h1, hx, rfl⟩⟩

/-- A list of directed states in which every cell is counted at most once has pairwise distinct cells. -/
theorem tableStates_pairwise_cell : ∀ (l : List LatticeHalfEdge),
    (∀ x, l.countP (fun e => decide (e.cell = x)) ≤ 1) → l.Pairwise (fun a b => a.cell ≠ b.cell)
  | [], _ => List.Pairwise.nil
  | a :: l, h => by
    apply List.pairwise_cons.mpr
    constructor
    · intro b hb hab
      have h1 := h a.cell
      rw [List.countP_cons] at h1
      have hpos : 0 < l.countP (fun e => decide (e.cell = a.cell)) :=
        List.countP_pos_iff.mpr ⟨b, hb, decide_eq_true hab.symm⟩
      have hself : (if decide (a.cell = a.cell) = true then 1 else 0) = 1 := ite_eq_left (decide_eq_true rfl)
      omega
    · apply tableStates_pairwise_cell l
      intro x
      have h1 := h x
      rw [List.countP_cons] at h1
      omega

/-- Among the recorded states kept by the site filter, every cell is counted at most once. -/
theorem tableSites_filter_countP_le_one (F : SymbolTable) (r : ReplayResult) (x : Cell) :
    ((traceStates r).filter (fun s => decide (tracePassCount r s.cell = 1) && tableExchanged F r s.cell)).countP
      (fun s => decide (s.cell = x)) ≤ 1 := by
  by_cases hpos : 0 < ((traceStates r).filter
      (fun s => decide (tracePassCount r s.cell = 1) && tableExchanged F r s.cell)).countP
      (fun s => decide (s.cell = x))
  · obtain ⟨s, hs, hsx⟩ := List.countP_pos_iff.mp hpos
    obtain ⟨_, hp⟩ := List.mem_filter.mp hs
    rw [Bool.and_eq_true, decide_eq_true_iff] at hp
    have hx : s.cell = x := decide_eq_true_iff.mp hsx
    have hle := List.Sublist.countP_le (p := fun s : LatticeHalfEdge => decide (s.cell = x))
      (List.filter_sublist (p := fun s => decide (tracePassCount r s.cell = 1) && tableExchanged F r s.cell)
        (l := traceStates r))
    have hone : (traceStates r).countP (fun s => decide (s.cell = x)) = 1 := by
      rw [← hx]
      show (r.path.map Visit.state).countP (fun e => decide (e.cell = s.cell)) = 1
      rw [List.countP_map]
      exact hp.1
    omega
  · omega

/-- **One site per cell** (pairwise distinct cells). -/
theorem tableSites_cells_pairwise (F : SymbolTable) (r : ReplayResult) :
    (tableSites F r).Pairwise (fun s s' => s.1 ≠ s'.1) := by
  show (((traceStates r).filter
      (fun s => decide (tracePassCount r s.cell = 1) && tableExchanged F r s.cell)).map
    (fun s => (s.cell, otherEntry s.cell s.side))).Pairwise (fun s s' => s.1 ≠ s'.1)
  rw [List.pairwise_map]
  exact tableStates_pairwise_cell _ (tableSites_filter_countP_le_one F r)

/-- **Exactly one representative per attachment cell**: the site cells are duplicate-free. -/
theorem tableSites_cells_nodup (F : SymbolTable) (r : ReplayResult) : ((tableSites F r).map Prod.fst).Nodup := by
  show List.Pairwise _ _
  rw [List.pairwise_map]
  exact tableSites_cells_pairwise F r

/-- Two entries of a list with pairwise distinct first components that share their first component are equal. -/
theorem tableSiteList_fst_unique : ∀ (l : List (Cell × Side)), l.Pairwise (fun s s' => s.1 ≠ s'.1) →
    ∀ a ∈ l, ∀ a' ∈ l, a.1 = a'.1 → a = a'
  | [], _, a, h, _, _, _ => by cases h
  | b :: l, hp, a, h, a', h', hc => by
    obtain ⟨hb, hl⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp h with h1 | h1
    · rcases List.mem_cons.mp h' with h2 | h2
      · rw [h1, h2]
      · subst h1
        exact absurd hc (hb a' h2)
    · rcases List.mem_cons.mp h' with h2 | h2
      · subst h2
        exact absurd hc.symm (hb a h1)
      · exact tableSiteList_fst_unique l hl a h1 a' h2 hc

/-- Two sites at one cell are the same site. -/
theorem tableSites_unique_cell (F : SymbolTable) (r : ReplayResult) (x : Cell) (u u' : Side)
    (h : (x, u) ∈ tableSites F r) (h' : (x, u') ∈ tableSites F r) : u = u' :=
  congrArg Prod.snd (tableSiteList_fst_unique _ (tableSites_cells_pairwise F r) (x, u) h (x, u') h' rfl)

/-- **No duplicate sites.** -/
theorem tableSites_nodup (F : SymbolTable) (r : ReplayResult) : (tableSites F r).Nodup := by
  show List.Pairwise _ _
  exact List.Pairwise.imp (fun h heq => h (congrArg Prod.fst heq)) (tableSites_cells_pairwise F r)

/-- The exchange decision depends on the decoded field only. -/
theorem tableExchanged_ext (F G : SymbolTable) (h : ∀ x, tableSymbols F x = tableSymbols G x) (r : ReplayResult)
    (x : Cell) : tableExchanged F r x = tableExchanged G r x := by
  show decide (rotorOf (tableSymbols F x + increment (tracePassCount r x)) ≠ rotorOf (tableSymbols F x)) =
    decide (rotorOf (tableSymbols G x + increment (tracePassCount r x)) ≠ rotorOf (tableSymbols G x))
  rw [h x]

/-- **Extensionality**: tables decoding to the same field generate the same sites from a recorded result. -/
theorem tableSites_ext (F G : SymbolTable) (h : ∀ x, tableSymbols F x = tableSymbols G x) (r : ReplayResult) :
    tableSites F r = tableSites G r := by
  have hf : (fun s : LatticeHalfEdge => decide (tracePassCount r s.cell = 1) && tableExchanged F r s.cell) =
      (fun s : LatticeHalfEdge => decide (tracePassCount r s.cell = 1) && tableExchanged G r s.cell) :=
    funext (fun s => by rw [tableExchanged_ext F G h r s.cell])
  show ((traceStates r).filter
      (fun s => decide (tracePassCount r s.cell = 1) && tableExchanged F r s.cell)).map
    (fun s => (s.cell, otherEntry s.cell s.side)) =
    ((traceStates r).filter
      (fun s => decide (tracePassCount r s.cell = 1) && tableExchanged G r s.cell)).map
    (fun s => (s.cell, otherEntry s.cell s.side))
  rw [hf]

/-- The other member of the entry pair differs from an entry side. -/
theorem otherEntry_ne_of_entry (x : Cell) (s : Side) (hs : entryB (oddColour x) s = true) : otherEntry x s ≠ s := by
  rcases otherEntry_pair x s hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h2, h1]
    exact (entryPair_ne _).symm
  · rw [h2, h1]
    exact entryPair_ne _

/-- **Soundness**: after a closed origin trace every generated representative is a semantic attachment site — a
singly passed exchanged cell and a half-edge off the origin curve (entry orientation: `tableSites_entry`). -/
theorem tableSites_sound (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed)
    (x : Cell) (u : Side) (h : (x, u) ∈ tableSites F (tableOriginTrace F fuel)) :
    AttachedAt (tableSymbols F) x u := by
  obtain ⟨s, hs, hsx, h1, hx, hu⟩ := (mem_tableSites F _ x u).mp h
  obtain ⟨v, hv, hvs⟩ := (mem_traceStates _ s).mp hs
  obtain ⟨hent, hon, _⟩ := (tableOriginTrace_mem F fuel hc v).mp hv
  rw [hvs] at hent hon
  have hvc : visitCount (tableSymbols F) x = 1 := by
    rw [← tableOriginTrace_passCount F fuel hc x]
    exact h1
  refine ⟨hvc, (tableExchanged_iff F fuel hc x).mp hx, ?_⟩
  subst hsx
  subst hu
  have hent' : entryB (oddColour s.cell) s.side = true := by
    rw [← isEntry_eq']
    exact hent
  intro hon'
  have hss := single_entry_side (tableSymbols F) s.cell hvc s.side hent' hon (otherEntry s.cell s.side)
    (otherEntry_entry s.cell s.side) hon'
  exact otherEntry_ne_of_entry s.cell s.side hent' hss.symm

/-- **Every generated representative is an entry half-edge satisfying `AttachedAt (tableSymbols F)`** (the
commission's first bullet as one statement: `tableSites_entry` with `tableSites_sound`). -/
theorem tableSites_sound_entry (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed)
    (x : Cell) (u : Side) (h : (x, u) ∈ tableSites F (tableOriginTrace F fuel)) :
    TruchetOrientation.isEntry (⟨x, u⟩ : LatticeHalfEdge) = true ∧ AttachedAt (tableSymbols F) x u :=
  ⟨tableSites_entry F _ x u h, tableSites_sound F fuel hc x u h⟩

/-- **Completeness up to the tile mate**: after a closed origin trace every semantic attachment site is represented;
the named half-edge is the listed representative or its in-cell mate. -/
theorem tableSites_complete (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed)
    (x : Cell) (u' : Side) (h : AttachedAt (tableSymbols F) x u') :
    ∃ u, (x, u) ∈ tableSites F (tableOriginTrace F fuel) ∧
      (u' = u ∨ u' = (tiling (tableSymbols F) x).mate u) := by
  obtain ⟨hvc, hex, hoff⟩ := h
  have h1 : tracePassCount (tableOriginTrace F fuel) x = 1 := by
    rw [tableOriginTrace_passCount F fuel hc x]
    exact hvc
  obtain ⟨v, hv, hvx⟩ := (tracePassCount_pos_iff (tableOriginTrace F fuel) x).mp (by omega)
  obtain ⟨hent, hon, _⟩ := (tableOriginTrace_mem F fuel hc v).mp hv
  have hsite : (x, otherEntry x v.state.side) ∈ tableSites F (tableOriginTrace F fuel) :=
    (mem_tableSites F _ x _).mpr ⟨v.state, (mem_traceStates _ _).mpr ⟨v, hv, rfl⟩, hvx, h1,
      (tableExchanged_iff F fuel hc x).mpr hex, rfl⟩
  refine ⟨otherEntry x v.state.side, hsite, ?_⟩
  have he_entry : entryB (oddColour x) (arcEntry (oddColour x) (tiling (tableSymbols F) x) u') = true :=
    arcEntry_entry _ _ _
  have he_off : ¬ OnGamma (tableSymbols F) ⟨x, arcEntry (oddColour x) (tiling (tableSymbols F) x) u'⟩ :=
    fun hg => hoff ((onGamma_arcEntry _ x u').mp hg)
  have hs_entry : entryB (oddColour x) v.state.side = true := by
    rw [← hvx, ← isEntry_eq']
    exact hent
  have hs_on : OnGamma (tableSymbols F) ⟨x, v.state.side⟩ := by
    rw [← hvx]
    exact hon
  have he_eq : arcEntry (oddColour x) (tiling (tableSymbols F) x) u' = otherEntry x v.state.side := by
    rcases otherEntry_pair x v.state.side hs_entry with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [h2']
      rcases (entry_iff_pair _ _).mp he_entry with he1 | he2
      · exfalso
        apply he_off
        rw [he1, ← h1']
        exact hs_on
      · exact he2
    · rw [h2']
      rcases (entry_iff_pair _ _).mp he_entry with he1 | he2
      · exact he1
      · exfalso
        apply he_off
        rw [he2, ← h1']
        exact hs_on
  rcases arcEntry_mem (oddColour x) (tiling (tableSymbols F) x) u' with hm | hm
  · exact Or.inl (hm.symm.trans he_eq)
  · refine Or.inr ?_
    rw [← he_eq, hm, Tile.mate_involutive]

/-- **Component independence**: the represented component contains the semantic attachment, whichever half-edge of
the other arc names it. -/
theorem tableSites_component (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed)
    (x : Cell) (u' : Side) (h : AttachedAt (tableSymbols F) x u') :
    ∃ u, (x, u) ∈ tableSites F (tableOriginTrace F fuel) ∧
      (tiling (tableSymbols F)).CurveConnected ⟨x, u⟩ ⟨x, u'⟩ := by
  obtain ⟨u, hu, hu' | hu'⟩ := tableSites_complete F fuel hc x u' h
  · refine ⟨u, hu, ?_⟩
    rw [hu']
    exact .refl _
  · refine ⟨u, hu, ?_⟩
    rw [hu']
    exact (AlternatingGraph.Connected.refl (G := (tiling (tableSymbols F)).curveGraph) ⟨x, u⟩).repairing

/-- The component of a listed representative is the component of ANY half-edge naming the attachment at that
cell (uniqueness by attachment CELL; one companion may still have several sites). -/
theorem tableSites_component_independent (F : SymbolTable) (fuel : Nat)
    (hc : (tableOriginTrace F fuel).outcome = .closed) (x : Cell) (u u' : Side)
    (hxu : (x, u) ∈ tableSites F (tableOriginTrace F fuel)) (h : AttachedAt (tableSymbols F) x u')
    (p : LatticeHalfEdge) :
    (tiling (tableSymbols F)).CurveConnected ⟨x, u⟩ p ↔ (tiling (tableSymbols F)).CurveConnected ⟨x, u'⟩ p := by
  obtain ⟨u₀, hu₀, hconn⟩ := tableSites_component F fuel hc x u' h
  have heq : u₀ = u := tableSites_unique_cell F _ x u₀ u hu₀ hxu
  subst heq
  constructor
  · intro hp
    exact (tiling (tableSymbols F)).curveGraph.connected_trans
      ((tiling (tableSymbols F)).curveGraph.connected_symm hconn) hp
  · intro hp
    exact (tiling (tableSymbols F)).curveGraph.connected_trans hconn hp

/-- **The attached companions, characterised by the sites**: a half-edge lies on a companion iff it is
curve-connected to a listed representative. -/
theorem tableSites_onCompanion_iff (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed)
    (p : LatticeHalfEdge) :
    OnCompanion (tableSymbols F) p ↔
      ∃ xu ∈ tableSites F (tableOriginTrace F fuel), (tiling (tableSymbols F)).CurveConnected ⟨xu.1, xu.2⟩ p := by
  constructor
  · rintro ⟨x, u', hatt, hconn⟩
    obtain ⟨u, hu, hxu⟩ := tableSites_component F fuel hc x u' hatt
    exact ⟨(x, u), hu, (tiling (tableSymbols F)).curveGraph.connected_trans hxu hconn⟩
  · rintro ⟨⟨x, u⟩, hxu, hconn⟩
    exact ⟨x, u, tableSites_sound F fuel hc x u hxu, hconn⟩

/-- **The empty site list**: after a closed origin trace there are no sites iff there is no attachment. -/
theorem tableSites_nil_iff (F : SymbolTable) (fuel : Nat) (hc : (tableOriginTrace F fuel).outcome = .closed) :
    tableSites F (tableOriginTrace F fuel) = [] ↔ ∀ x u, ¬ AttachedAt (tableSymbols F) x u := by
  constructor
  · intro hnil x u hatt
    obtain ⟨u₀, hu₀, _⟩ := tableSites_complete F fuel hc x u hatt
    rw [hnil] at hu₀
    cases hu₀
  · intro hno
    cases hL : tableSites F (tableOriginTrace F fuel) with
    | nil => rfl
    | cons xu rest =>
      exfalso
      obtain ⟨a, b⟩ := xu
      have hmem : (a, b) ∈ tableSites F (tableOriginTrace F fuel) := by
        rw [hL]
        exact List.mem_cons_self ..
      exact hno a b (tableSites_sound F fuel hc a b hmem)

end TurmiteLean.Parity
