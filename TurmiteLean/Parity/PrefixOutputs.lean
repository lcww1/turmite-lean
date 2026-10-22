import TurmiteLean.Parity.PrefixReconstruction

/-!
# Pass counts, symbol parities, the exchange set and the sites of lap i+2 from the reconstructed curve

Operational definitions on the record and a recorded path (no σ₀, return index, history, tiling or label):

* `passCountOf path x`: the number of recorded directed states at `x` — one per traversed tile arc (a
  recorded state is the entry side of its arc), so a doubly passed cell contributes two; directed states,
  tile arcs, physical edges and cells stay distinct.
* `arcOfState R e`: the stored (cell, corner) arc of the state's tile — the T_{i+2} tile recovered from the
  record — through its side; `reconstructedArcs R path` collects them.
* `parityAt R x = recoverParity2 R.erase x`: the EXISTING state-only recovery of σ_{i+2} mod 2 on K2.
* `ExchangedOf R path x`: the global rule with the curve-membership restriction explicit — count two, or
  count one with odd recovered parity; an unvisited cell has count zero and never enters.
* `otherEntry x s`: the entry side of the other arc of `x` — the other member of the entry pair — the
  deterministic representative; `sitesOf R path`: the singly passed cells with odd parity (exchanged singly
  passed cells), each with that representative, one entry per site (a singly passed cell has one recorded
  state).
* `reconstructPrefix R D` packages nodes (1)–(4).

At an actual return realising the record (block-aligned start, any presentation of the old domain; no odd
return, no reflection symmetry, no external oracle): the counts are `visitCount (lapIter (i+2) σ₀)`
(`passCount_eq`), the arcs are the registered arcs of Γ_{i+2} (`arcs_iff`), the parity is the actual
σ_{i+2} mod 2 on the whole presented domain — every curve cell lies in it, hence in K2 (`parity_eq`,
`parity_gamma`), the exchange set is EXACTLY `Exchanged (lapIter (i+2) σ₀)` on every cell, outside the
curve included (`exchanged_iff'`), and the sites are sound and complete for the existing lap-(i+2) site
definition `SiteAt σ₀ (i+2)` with the selected arc off Γ_{i+2} (`sites_sound`, `sites_complete`,
`sites_unique`). `reconstruct_actual` states the same against the actual walker state at T_{i+2} through
`W_returnTime`; `reconstruct_same_prefix` and `reconstruct_ext`: two actual returns realising one record,
with any presentations, receive the same reconstructed prefix (the traversal is a function of the record and
the presentation's membership; a closed outcome is stable under the larger budget), so their curves' entry
half-edges, pass counts and exchange sets agree.

These are proved properties of a noncomputable operational model reading finite stored data; no executable
extraction is claimed.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The outputs -/

noncomputable def passCountOf (path : List LatticeHalfEdge) (x : Cell) : Nat :=
  path.countP (fun e => decide (e.cell = x))

noncomputable def arcOfState (R : StoredArcState) (e : LatticeHalfEdge) : Option StoredArc :=
  (R.recoverRotor2 e.cell).map (fun r => ⟨e.cell, (Tile.ofRotor (oddColour e.cell) r).corner e.side⟩)

noncomputable def reconstructedArcs (R : StoredArcState) (path : List LatticeHalfEdge) : List StoredArc :=
  path.filterMap (arcOfState R)

noncomputable def parityAt (R : StoredArcState) (x : Cell) : Option Parity := recoverParity2 R.erase x

/-- The exchange rule with the curve-membership restriction explicit. -/
def ExchangedOf (R : StoredArcState) (path : List LatticeHalfEdge) (x : Cell) : Prop :=
  passCountOf path x = 2 ∨ (passCountOf path x = 1 ∧ parityAt R x = some 1)

/-- The entry side of the other arc: the other member of the entry pair. -/
def otherEntry (x : Cell) (s : Side) : Side :=
  if s = (entryPair (oddColour x)).1 then (entryPair (oddColour x)).2 else (entryPair (oddColour x)).1

/-- The sites: singly passed cells with odd recovered parity, each with the entry representative of its
other arc. -/
noncomputable def sitesOf (R : StoredArcState) (path : List LatticeHalfEdge) : List (Cell × Side) :=
  (path.filter (fun e => decide (passCountOf path e.cell = 1 ∧ parityAt R e.cell = some 1))).map
    (fun e => (e.cell, otherEntry e.cell e.side))

/-- Nodes (1)–(4), packaged. -/
structure M6Prefix where
  gamma : PrefixResult
  passCount : Cell → Nat
  arcs : List StoredArc
  parity : Cell → Option Parity
  exchanged : Cell → Prop
  sites : List (Cell × Side)

noncomputable def reconstructPrefix (R : StoredArcState) (D : List Cell) : M6Prefix :=
  ⟨reconstructGamma R D, passCountOf (reconstructGamma R D).path, reconstructedArcs R (reconstructGamma R D).path,
    parityAt R, ExchangedOf R (reconstructGamma R D).path, sitesOf R (reconstructGamma R D).path⟩

theorem otherEntry_entry (x : Cell) (s : Side) : entryB (oddColour x) (otherEntry x s) = true := by
  unfold otherEntry
  by_cases h : s = (entryPair (oddColour x)).1
  · simp only [h, ↓reduceIte]
    exact entryPair_snd_entry _
  · simp only [h, ↓reduceIte]
    exact entryPair_fst_entry _

theorem otherEntry_pair (x : Cell) (s : Side) (hs : entryB (oddColour x) s = true) :
    (s = (entryPair (oddColour x)).1 ∧ otherEntry x s = (entryPair (oddColour x)).2) ∨
    (s = (entryPair (oddColour x)).2 ∧ otherEntry x s = (entryPair (oddColour x)).1) := by
  unfold otherEntry
  rcases (entry_iff_pair _ s).mp hs with h | h
  · left
    refine ⟨h, ?_⟩
    simp only [h, ↓reduceIte]
  · right
    refine ⟨h, ?_⟩
    have hne : ¬ s = (entryPair (oddColour x)).1 := by
      rw [h]
      exact (entryPair_ne _).symm
    simp only [hne, ↓reduceIte]

/-- At a singly passed cell exactly one entry side lies on the curve. -/
theorem single_entry_side (σ : SymbolField) (x : Cell) (h1 : visitCount σ x = 1) (s : Side)
    (hs : entryB (oddColour x) s = true) (hon : OnGamma σ ⟨x, s⟩) (s' : Side)
    (hs' : entryB (oddColour x) s' = true) (hon' : OnGamma σ ⟨x, s'⟩) : s = s' := by
  rcases (visitCount_one_iff σ x).mp h1 with ⟨_, hp2⟩ | ⟨hp1, _⟩
  · rcases (entry_iff_pair _ s).mp hs with rfl | rfl <;> rcases (entry_iff_pair _ s').mp hs' with rfl | rfl
    · rfl
    · exact absurd hon' hp2
    · exact absurd hon hp2
    · rfl
  · rcases (entry_iff_pair _ s).mp hs with rfl | rfl <;> rcases (entry_iff_pair _ s').mp hs' with rfl | rfl
    · rfl
    · exact absurd hon hp1
    · exact absurd hon' hp1
    · rfl

/-! ## At the actual return -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- **Pass counts** are the visit multiplicities of Γ_{i+2}. -/
theorem passCount_eq (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D) (x : Cell) :
    passCountOf (reconstructGamma R D).path x = visitCount (lapIter (i + 2) σ₀) x := by
  obtain ⟨lap⟩ := exists_lap (finiteOrigin_iter (i + 2) σ₀ hb.finiteRotorSupport)
  unfold passCountOf
  rw [← List.countP_reverse, reconstruct_path hR hD lap, List.countP_map]
  have h := lap.occurrences_eq_visitCount x
  unfold Lap.occurrences visitsBefore at h
  show (List.range lap.length).countP (fun k => decide ((itinerary (lapIter (i + 2) σ₀) k).cell = x)) = _
  rw [h]

theorem arcOfState_eq (hR : RealisesArcs R σ₀ i) (hD : PresentsOld R D) (e : LatticeHalfEdge)
    (he : OnGamma (lapIter (i + 2) σ₀) e) :
    arcOfState R e = some ⟨e.cell, (tiling (lapIter (i + 2) σ₀) e.cell).corner e.side⟩ := by
  unfold arcOfState
  rw [hR.recoverRotor2_eq e.cell (presented_material hD (onGamma2_mem hR hD e he)), Option.map_some, ← tiling_apply]

/-- **The reconstructed arcs are the registered arcs of Γ_{i+2}.** -/
theorem arcs_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D) (a : StoredArc) :
    a ∈ reconstructedArcs R (reconstructGamma R D).path ↔
      arcsOf (tiling (lapIter (i + 2) σ₀)) (OnGamma (lapIter (i + 2) σ₀)) a := by
  unfold reconstructedArcs
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨e, he, ha⟩
    obtain ⟨_, hon⟩ := (reconstruct_mem hR hb hD e).mp he
    rw [arcOfState_eq hR hD e hon] at ha
    cases ha
    exact ⟨e.side, hon, rfl⟩
  · rintro ⟨s, hs, hc⟩
    have hs' : OnGamma (lapIter (i + 2) σ₀) ⟨a.cell, arcEntry (oddColour a.cell) (tiling (lapIter (i + 2) σ₀) a.cell) s⟩ :=
      (onGamma_arcEntry _ a.cell s).mpr hs
    have he' : TruchetOrientation.isEntry
        (⟨a.cell, arcEntry (oddColour a.cell) (tiling (lapIter (i + 2) σ₀) a.cell) s⟩ : LatticeHalfEdge) = true := by
      rw [isEntry_eq']
      exact arcEntry_entry _ _ s
    refine ⟨_, (reconstruct_mem hR hb hD _).mpr ⟨he', hs'⟩, ?_⟩
    rw [arcOfState_eq hR hD _ hs']
    have hcorner : (tiling (lapIter (i + 2) σ₀) a.cell).corner
        (arcEntry (oddColour a.cell) (tiling (lapIter (i + 2) σ₀) a.cell) s) =
        (tiling (lapIter (i + 2) σ₀) a.cell).corner s := by
      rcases arcEntry_mem (oddColour a.cell) (tiling (lapIter (i + 2) σ₀) a.cell) s with h | h
      · rw [h]
      · rw [h, Tile.partner_same_corner]
    show some (⟨a.cell, _⟩ : StoredArc) = some a
    rw [hcorner, ← hc]

/-- **Parity** on the presented domain: the existing recovery is the actual σ_{i+2} mod 2 there (every
presented cell lies in K2). -/
theorem parity_eq (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D) (x : Cell)
    (hx : x ∈ D) : parityAt R x = some (parity (lapIter (i + 2) σ₀ x)) :=
  recoverParity2_correct σ₀ hb i R.erase hR.erase_realises x (presented_k2 hD hx)

/-- Every curve cell lies in the recovery domain. -/
theorem parity_gamma (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D) (x : Cell)
    (hx : GammaCell (lapIter (i + 2) σ₀) x) : parityAt R x = some (parity (lapIter (i + 2) σ₀ x)) :=
  parity_eq hR hb hD x (gamma2_cell_mem hR hD x hx)

/-- **The exchange set**, exactly, on every cell — outside the reconstructed curve included. -/
theorem exchanged_iff' (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D) (x : Cell) :
    ExchangedOf R (reconstructGamma R D).path x ↔ Exchanged (lapIter (i + 2) σ₀) x := by
  unfold ExchangedOf
  rw [passCount_eq hR hb hD x, exchanged_iff]
  constructor
  · rintro (h2 | ⟨h1, hp⟩)
    · exact Or.inr h2
    · left
      refine ⟨h1, ?_⟩
      have hx : GammaCell (lapIter (i + 2) σ₀) x := (gammaCell_iff _ x).mpr (by omega)
      rw [parity_gamma hR hb hD x hx] at hp
      exact Option.some.inj hp
  · rintro (⟨h1, hp⟩ | h2)
    · right
      refine ⟨h1, ?_⟩
      have hx : GammaCell (lapIter (i + 2) σ₀) x := (gammaCell_iff _ x).mpr (by omega)
      rw [parity_gamma hR hb hD x hx, hp]
    · exact Or.inl h2

/-- **Sites are sound**: every returned site is singly passed and exchanged by lap i+2, its selected side is
an entry side off Γ_{i+2}. -/
theorem sites_sound (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D) (x : Cell)
    (u : Side) (h : (x, u) ∈ sitesOf R (reconstructGamma R D).path) :
    SiteAt σ₀ (i + 2) x u ∧ TruchetOrientation.isEntry ⟨x, u⟩ = true := by
  unfold sitesOf at h
  obtain ⟨e, he, hxu⟩ := List.mem_map.mp h
  obtain ⟨hpath, hcond⟩ := List.mem_filter.mp he
  have hcond' : passCountOf (reconstructGamma R D).path e.cell = 1 ∧ parityAt R e.cell = some 1 :=
    decide_eq_true_iff.mp hcond
  have hx : e.cell = x := (Prod.mk.inj hxu).1
  have hu : otherEntry e.cell e.side = u := (Prod.mk.inj hxu).2
  subst hx
  subst hu
  obtain ⟨hent, hon⟩ := (reconstruct_mem hR hb hD e).mp hpath
  rw [passCount_eq hR hb hD] at hcond'
  obtain ⟨h1, hp⟩ := hcond'
  have hgam : GammaCell (lapIter (i + 2) σ₀) e.cell := (gammaCell_iff _ _).mpr (by omega)
  rw [parity_gamma hR hb hD e.cell hgam] at hp
  have hex : Exchanged (lapIter (i + 2) σ₀) e.cell :=
    (exchanged_single_iff _ e.cell h1).mpr (Option.some.inj hp)
  have hent' : entryB (oddColour e.cell) e.side = true := by
    rw [← isEntry_eq']
    exact hent
  have hoff : ¬ OnGamma (lapIter (i + 2) σ₀) ⟨e.cell, otherEntry e.cell e.side⟩ := by
    rcases otherEntry_pair e.cell e.side hent' with ⟨hs, ho⟩ | ⟨hs, ho⟩
    · rw [ho]
      rcases (visitCount_one_iff _ e.cell).mp h1 with ⟨_, hn⟩ | ⟨hn, _⟩
      · exact hn
      · exfalso
        apply hn
        rw [← hs]
        exact hon
    · rw [ho]
      rcases (visitCount_one_iff _ e.cell).mp h1 with ⟨_, hn⟩ | ⟨hn, _⟩
      · exfalso
        apply hn
        rw [← hs]
        exact hon
      · exact hn
  refine ⟨⟨h1, hex, hoff⟩, ?_⟩
  rw [isEntry_eq']
  exact otherEntry_entry e.cell e.side

/-- **Sites are complete**: every lap-(i+2) site is represented, and any side of its other arc is the
selected representative or its tile mate. -/
theorem sites_complete (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D) (x : Cell)
    (u' : Side) (h : SiteAt σ₀ (i + 2) x u') :
    ∃ u, (x, u) ∈ sitesOf R (reconstructGamma R D).path ∧
      (u' = u ∨ u' = (tiling (lapIter (i + 2) σ₀) x).mate u) := by
  obtain ⟨h1, hex, hoff⟩ := h
  obtain ⟨p, hp_on, hp_pair⟩ : ∃ p, OnGamma (lapIter (i + 2) σ₀) ⟨x, p⟩ ∧
      (p = (entryPair (oddColour x)).1 ∨ p = (entryPair (oddColour x)).2) := by
    rcases (visitCount_one_iff _ x).mp h1 with ⟨hh, _⟩ | ⟨_, hh⟩
    · exact ⟨_, hh, Or.inl rfl⟩
    · exact ⟨_, hh, Or.inr rfl⟩
  have hpent : entryB (oddColour x) p = true := (entry_iff_pair _ p).mpr hp_pair
  have hmem : (⟨x, p⟩ : LatticeHalfEdge) ∈ (reconstructGamma R D).path :=
    (reconstruct_mem hR hb hD _).mpr ⟨by rw [isEntry_eq']; exact hpent, hp_on⟩
  refine ⟨otherEntry x p, ?_, ?_⟩
  · unfold sitesOf
    apply List.mem_map.mpr
    refine ⟨⟨x, p⟩, List.mem_filter.mpr ⟨hmem, decide_eq_true_iff.mpr ⟨?_, ?_⟩⟩, rfl⟩
    · rw [passCount_eq hR hb hD]
      exact h1
    · rw [parity_gamma hR hb hD x ((gammaCell_iff _ x).mpr (by omega)), (exchanged_single_iff _ x h1).mp hex]
  · have hu'e : entryB (oddColour x) (arcEntry (oddColour x) (tiling (lapIter (i + 2) σ₀) x) u') = true :=
      arcEntry_entry _ _ _
    have hu'off : ¬ OnGamma (lapIter (i + 2) σ₀) ⟨x, arcEntry (oddColour x) (tiling (lapIter (i + 2) σ₀) x) u'⟩ :=
      fun hh => hoff ((onGamma_arcEntry _ x u').mp hh)
    have hae : arcEntry (oddColour x) (tiling (lapIter (i + 2) σ₀) x) u' = otherEntry x p := by
      rcases otherEntry_pair x p hpent with ⟨hs, ho⟩ | ⟨hs, ho⟩
      · rw [ho]
        rcases (entry_iff_pair _ _).mp hu'e with h' | h'
        · exfalso
          apply hu'off
          rw [h', ← hs]
          exact hp_on
        · exact h'
      · rw [ho]
        rcases (entry_iff_pair _ _).mp hu'e with h' | h'
        · exact h'
        · exfalso
          apply hu'off
          rw [h', ← hs]
          exact hp_on
    rcases arcEntry_mem (oddColour x) (tiling (lapIter (i + 2) σ₀) x) u' with h' | h'
    · left
      rw [← hae, h']
    · right
      rw [← hae, h', Tile.mate_involutive]

/-- **One entry per site**: a site cell carries one recorded state, so one selected representative. -/
theorem sites_unique (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D) (x : Cell)
    (u u' : Side) (h : (x, u) ∈ sitesOf R (reconstructGamma R D).path)
    (h' : (x, u') ∈ sitesOf R (reconstructGamma R D).path) : u = u' := by
  unfold sitesOf at h h'
  obtain ⟨e, he, hxu⟩ := List.mem_map.mp h
  obtain ⟨e', he', hxu'⟩ := List.mem_map.mp h'
  obtain ⟨hpath, hcond⟩ := List.mem_filter.mp he
  obtain ⟨hpath', _⟩ := List.mem_filter.mp he'
  have hcond' : passCountOf (reconstructGamma R D).path e.cell = 1 ∧ parityAt R e.cell = some 1 :=
    decide_eq_true_iff.mp hcond
  have hx : e.cell = x := (Prod.mk.inj hxu).1
  have hx' : e'.cell = x := (Prod.mk.inj hxu').1
  have hu : otherEntry e.cell e.side = u := (Prod.mk.inj hxu).2
  have hu' : otherEntry e'.cell e'.side = u' := (Prod.mk.inj hxu').2
  obtain ⟨hent, hon⟩ := (reconstruct_mem hR hb hD e).mp hpath
  obtain ⟨hent', hon'⟩ := (reconstruct_mem hR hb hD e').mp hpath'
  rw [passCount_eq hR hb hD] at hcond'
  have h1 : visitCount (lapIter (i + 2) σ₀) x = 1 := by
    rw [← hx]
    exact hcond'.1
  have hpe : entryB (oddColour x) e.side = true := by
    rw [← hx, ← isEntry_eq']
    exact hent
  have hpe' : entryB (oddColour x) e'.side = true := by
    rw [← hx', ← isEntry_eq']
    exact hent'
  have hon1 : OnGamma (lapIter (i + 2) σ₀) ⟨x, e.side⟩ := by
    rw [← hx]
    exact hon
  have hon1' : OnGamma (lapIter (i + 2) σ₀) ⟨x, e'.side⟩ := by
    rw [← hx']
    exact hon'
  have hs := single_entry_side _ x h1 e.side hpe hon1 e'.side hpe' hon1'
  rw [← hu, ← hu', hx, hx', hs]

/-- **The prefix against the actual walker state at T_{i+2}** (through `W_returnTime`). -/
theorem reconstruct_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D) :
    (∀ e, e ∈ (reconstructGamma R D).path ↔ (TruchetOrientation.isEntry e = true ∧
      OnGamma (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols e)) ∧
    (∀ x, passCountOf (reconstructGamma R D).path x =
      visitCount (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols x) ∧
    (∀ x, x ∈ D → parityAt R x = some (parity ((W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols x))) ∧
    (∀ x, ExchangedOf R (reconstructGamma R D).path x ↔
      Exchanged (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols x) ∧
    (∀ x u, (x, u) ∈ sitesOf R (reconstructGamma R D).path →
      AttachedAt (W σ₀ (returnTime σ₀ hb.finiteRotorSupport (i + 2))).symbols x u) := by
  rw [W_returnTime_symbols σ₀ hb (i + 2)]
  exact ⟨reconstruct_mem hR hb hD, passCount_eq hR hb hD, fun x hx => parity_eq hR hb hD x hx,
    exchanged_iff' hR hb hD, fun x u h => (sites_sound hR hb hD x u h).1⟩

end Actual

/-! ## Extensionality -/

/-- **Two actual returns realising one record receive the same reconstructed prefix**, with any
presentations of the old domain. -/
theorem reconstruct_same_prefix {R : StoredArcState} {σ₀ σ₀' : SymbolField} {i i' : Nat} {D D' : List Cell}
    (hR : RealisesArcs R σ₀ i) (hR' : RealisesArcs R σ₀' i') (hb : BlockAligned σ₀) (hb' : BlockAligned σ₀')
    (hD : PresentsOld R D) (hD' : PresentsOld R D') :
    reconstructGamma R D = reconstructGamma R D' ∧ reconstructPrefix R D = reconstructPrefix R D' := by
  have hmem : ∀ x, x ∈ D ↔ x ∈ D' := fun x => (hD x).trans (hD' x).symm
  have h := reconstruct_eq_of_closed R D D' hmem (reconstruct_closed hR hb hD) (reconstruct_closed hR' hb' hD')
  refine ⟨h, ?_⟩
  unfold reconstructPrefix
  rw [h]

/-- Consequently the two returns' curves have the same entry half-edges, pass counts and exchange sets. -/
theorem reconstruct_ext {R : StoredArcState} {σ₀ σ₀' : SymbolField} {i i' : Nat} {D D' : List Cell}
    (hR : RealisesArcs R σ₀ i) (hR' : RealisesArcs R σ₀' i') (hb : BlockAligned σ₀) (hb' : BlockAligned σ₀')
    (hD : PresentsOld R D) (hD' : PresentsOld R D') :
    (∀ e, TruchetOrientation.isEntry e = true →
      (OnGamma (lapIter (i + 2) σ₀) e ↔ OnGamma (lapIter (i' + 2) σ₀') e)) ∧
    (∀ x, visitCount (lapIter (i + 2) σ₀) x = visitCount (lapIter (i' + 2) σ₀') x) ∧
    (∀ x, Exchanged (lapIter (i + 2) σ₀) x ↔ Exchanged (lapIter (i' + 2) σ₀') x) := by
  have h := (reconstruct_same_prefix hR hR' hb hb' hD hD').1
  refine ⟨fun e he => ?_, fun x => ?_, fun x => ?_⟩
  · have h1 := reconstruct_mem hR hb hD e
    have h2 := reconstruct_mem hR' hb' hD' e
    rw [h] at h1
    constructor
    · intro hon
      exact (h2.mp (h1.mpr ⟨he, hon⟩)).2
    · intro hon
      exact (h1.mp (h2.mpr ⟨he, hon⟩)).2
  · rw [← passCount_eq hR hb hD x, ← passCount_eq hR' hb' hD' x, h]
  · rw [← exchanged_iff' hR hb hD x, ← exchanged_iff' hR' hb' hD' x, h]

end TurmiteLean.Parity
