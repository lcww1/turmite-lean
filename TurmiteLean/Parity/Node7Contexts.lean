import TurmiteLean.Parity.Gamma3Transcript
import TurmiteLean.Parity.DecisionAnchor

/-!
# Node (7): automatic decision-context generation from captured data

The node-(7) decision cells of `M6_DEPENDENCY_GRAPH.md` are the cells of Γ_{i+3} passed once, off cells(Γ_{i+2})
and off K2_i (`Node7Domain`). The context factory reads nothing but captured data: the captured Γ_{i+3}
replay `r : ReplayResult` (node (6)), the reconstructed Γ_{i+2} path `path2` (node (1)) and the stored record
`R`. No σ₀, return index, history, semantic tiling or validity certificate is an input.

* `Node7Pred R path2 r s`: the recorded directed state `s` of the replay lies in a cell passed once by the replay
  (`passCount3 r s.cell = 1`), with no occurrence on the reconstructed Γ_{i+2} (`passCountOf path2 s.cell = 0`)
  and outside the record's K2 domain (`¬ R.erase.K2Dom s.cell`).
* `node7Contexts R path2 r`: for each recorded state passing the predicate, in recording order, the context
  `⟨.node7, s.cell, otherEntry s.cell s.side⟩` — the role entry is the replayed state itself, and the other arc's
  deterministic entry representative is the other member of the cell's entry pair (`otherEntry`, the existing
  entry-orientation machinery). No semantic witness is chosen.

Proved operationally (arbitrary data): the exact membership characterisation and provenance
(`mem_node7Contexts`), the empty list (`node7Contexts_nil`), the kind (`node7Contexts_kind`), entry starts
(`node7Contexts_start_entry`), the cell facts (`node7Contexts_cell`), coverage of every decision cell of the
replay (`node7Contexts_covers`), uniqueness by decision cell (`node7Contexts_cells_pairwise`,
`node7Contexts_cells_nodup`, `node7Contexts_nodup`, `node7Contexts_unique_cell`). At an actual return with the
node-(5) execution complete: the predicate is the semantic `Node7Domain` (`node7Pred_iff`), every generated
context is `ValidContext` (`node7Contexts_valid`), every semantic node-(7) cell is represented exactly once
(`node7Domain_represented`, `node7Domain_unique`), and the selected arc is the correct other arc at T_{i+3} and,
by untouchedness, at T_i (`node7Contexts_other_arc`). Validity and coverage are derived, never assumed.
-/

namespace TurmiteLean.Parity
open Classical

/-- The recorded directed states of a replay (the role entries), as recorded. -/
def replayStates (r : ReplayResult) : List LatticeHalfEdge := r.path.map Visit.state

theorem passCount3_eq_states (r : ReplayResult) (x : Cell) : passCount3 r x = passCountOf (replayStates r) x := by
  unfold passCount3 replayStates passCountOf
  rw [List.countP_map]
  rfl

theorem mem_replayStates (r : ReplayResult) (s : LatticeHalfEdge) : s ∈ replayStates r ↔ ∃ v ∈ r.path, v.state = s := by
  unfold replayStates
  rw [List.mem_map]

/-- The node-(7) decision predicate on a recorded state: its cell is passed once by the replay, absent from
the reconstructed Γ_{i+2}, and outside the record's K2 domain. -/
def Node7Pred (R : StoredArcState) (path2 : List LatticeHalfEdge) (r : ReplayResult) (s : LatticeHalfEdge) : Prop :=
  passCount3 r s.cell = 1 ∧ passCountOf path2 s.cell = 0 ∧ ¬ R.erase.K2Dom s.cell

/-- The context of a recorded role entry: kind node 7, its cell, the other member of the entry pair. -/
def node7Context (s : LatticeHalfEdge) : DecisionContext := ⟨.node7, s.cell, otherEntry s.cell s.side⟩

/-- **The context factory.** -/
noncomputable def node7Contexts (R : StoredArcState) (path2 : List LatticeHalfEdge) (r : ReplayResult) :
    List DecisionContext :=
  ((replayStates r).filter (fun s => decide (Node7Pred R path2 r s))).map node7Context

section Operational
variable (R : StoredArcState) (path2 : List LatticeHalfEdge) (r : ReplayResult)

/-- **Exact membership and provenance.** -/
theorem mem_node7Contexts (ctx : DecisionContext) :
    ctx ∈ node7Contexts R path2 r ↔ ∃ s ∈ replayStates r, Node7Pred R path2 r s ∧ ctx = node7Context s := by
  unfold node7Contexts
  rw [List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨hmem, hp⟩ := List.mem_filter.mp hs
    exact ⟨s, hmem, decide_eq_true_iff.mp hp, rfl⟩
  · rintro ⟨s, hmem, hp, rfl⟩
    exact ⟨s, List.mem_filter.mpr ⟨hmem, decide_eq_true_iff.mpr hp⟩, rfl⟩

/-- An empty replay path generates no context. -/
theorem node7Contexts_nil (out : ReplayOutcome) : node7Contexts R path2 ⟨out, []⟩ = [] := rfl

theorem node7Contexts_kind (ctx : DecisionContext) (h : ctx ∈ node7Contexts R path2 r) : ctx.kind = .node7 := by
  obtain ⟨s, _, _, rfl⟩ := (mem_node7Contexts R path2 r ctx).mp h
  rfl

/-- The cell facts of a generated context. -/
theorem node7Contexts_cell (ctx : DecisionContext) (h : ctx ∈ node7Contexts R path2 r) :
    passCount3 r ctx.cell = 1 ∧ passCountOf path2 ctx.cell = 0 ∧ ¬ R.erase.K2Dom ctx.cell := by
  obtain ⟨s, _, hp, rfl⟩ := (mem_node7Contexts R path2 r ctx).mp h
  exact hp

/-- **Generated contexts have entry starts.** -/
theorem node7Contexts_start_entry (ctx : DecisionContext) (h : ctx ∈ node7Contexts R path2 r) :
    TruchetOrientation.isEntry ctx.start = true := by
  obtain ⟨s, _, _, rfl⟩ := (mem_node7Contexts R path2 r ctx).mp h
  show TruchetOrientation.isEntry ⟨s.cell, otherEntry s.cell s.side⟩ = true
  rw [isEntry_eq']
  exact otherEntry_entry s.cell s.side

/-- The role entry of a generated context is a recorded state at its cell passing the predicate. -/
theorem node7Contexts_role (ctx : DecisionContext) (h : ctx ∈ node7Contexts R path2 r) :
    ∃ s ∈ replayStates r, s.cell = ctx.cell ∧ Node7Pred R path2 r s ∧ ctx.other = otherEntry s.cell s.side := by
  obtain ⟨s, hs, hp, rfl⟩ := (mem_node7Contexts R path2 r ctx).mp h
  exact ⟨s, hs, rfl, hp, rfl⟩

/-- **Coverage**: every decision cell of the replay (some recorded state in it, passing the predicate)
has a generated context. -/
theorem node7Contexts_covers (x : Cell) (s : LatticeHalfEdge) (hs : s ∈ replayStates r) (hsx : s.cell = x)
    (hp : Node7Pred R path2 r s) : ∃ ctx ∈ node7Contexts R path2 r, ctx.cell = x :=
  ⟨node7Context s, (mem_node7Contexts R path2 r _).mpr ⟨s, hs, hp, rfl⟩, hsx⟩

/-- Among the states passing the predicate every cell is counted at most once (the count-one clause). -/
theorem node7_filter_countP_le_one (x : Cell) :
    ((replayStates r).filter (fun s => decide (Node7Pred R path2 r s))).countP (fun s => decide (s.cell = x)) ≤ 1 := by
  by_cases hpos : 0 < ((replayStates r).filter (fun s => decide (Node7Pred R path2 r s))).countP
      (fun s => decide (s.cell = x))
  · obtain ⟨s, hs, hsx⟩ := List.countP_pos_iff.mp hpos
    obtain ⟨_, hp⟩ := List.mem_filter.mp hs
    have hp' : Node7Pred R path2 r s := decide_eq_true_iff.mp hp
    have hx : s.cell = x := decide_eq_true_iff.mp hsx
    have hsub : ((replayStates r).filter (fun s => decide (Node7Pred R path2 r s))).Sublist (replayStates r) :=
      List.filter_sublist
    have hle := List.Sublist.countP_le (p := fun s : LatticeHalfEdge => decide (s.cell = x)) hsub
    have hone : (replayStates r).countP (fun s => decide (s.cell = x)) = 1 := by
      show passCountOf (replayStates r) x = 1
      rw [← passCount3_eq_states, ← hx]
      exact hp'.1
    omega
  · omega

/-- **Uniqueness by decision cell**: the generated contexts have pairwise distinct cells. -/
theorem node7Contexts_cells_pairwise : (node7Contexts R path2 r).Pairwise (fun c c' => c.cell ≠ c'.cell) := by
  unfold node7Contexts
  rw [List.pairwise_map]
  exact pairwise_cell_of_countP_le_one _ (node7_filter_countP_le_one R path2 r)

theorem node7Contexts_cells_nodup : ((node7Contexts R path2 r).map (fun c => c.cell)).Nodup := by
  show List.Pairwise _ _
  rw [List.pairwise_map]
  exact node7Contexts_cells_pairwise R path2 r

theorem node7Contexts_nodup : (node7Contexts R path2 r).Nodup := by
  show List.Pairwise _ _
  exact List.Pairwise.imp (fun h heq => h (congrArg DecisionContext.cell heq)) (node7Contexts_cells_pairwise R path2 r)

/-- Two members of a cell-pairwise-distinct list with one cell are the same member. -/
theorem pairwise_cell_unique : ∀ (l : List DecisionContext), l.Pairwise (fun c c' => c.cell ≠ c'.cell) →
    ∀ ctx ∈ l, ∀ ctx' ∈ l, ctx.cell = ctx'.cell → ctx = ctx'
  | [], _, ctx, h, _, _, _ => by cases h
  | a :: l, hp, ctx, h, ctx', h', hc => by
    obtain ⟨ha, hl⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp h with h1 | h1
    · rcases List.mem_cons.mp h' with h2 | h2
      · rw [h1, h2]
      · subst h1
        exact absurd hc (ha ctx' h2)
    · rcases List.mem_cons.mp h' with h2 | h2
      · subst h2
        exact absurd hc.symm (ha ctx h1)
      · exact pairwise_cell_unique l hl ctx h1 ctx' h2 hc

theorem node7Contexts_unique_cell (ctx ctx' : DecisionContext) (h : ctx ∈ node7Contexts R path2 r)
    (h' : ctx' ∈ node7Contexts R path2 r) (hc : ctx.cell = ctx'.cell) : ctx = ctx' :=
  pairwise_cell_unique _ (node7Contexts_cells_pairwise R path2 r) ctx h ctx' h' hc

end Operational

/-! ## At an actual return -/

section Actual
variable {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} {D : List Cell}

/-- The recorded states of the actual replay are exactly the entry half-edges of Γ_{i+3}. -/
theorem replayStates_mem_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (s : LatticeHalfEdge) :
    s ∈ replayStates (replayGamma3 R D (foldSites R o (siteListOf R D) b)) ↔
      (TruchetOrientation.isEntry s = true ∧ OnGamma (lapIter (i + 3) σ₀) s) := by
  rw [mem_replayStates]
  constructor
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨he, hon, _⟩ := (replayGamma3_mem hR hb hD o ho b hall v).mp hv
    exact ⟨he, hon⟩
  · rintro ⟨he, hon⟩
    exact ⟨⟨s, tiling (lapIter (i + 3) σ₀) s.cell⟩, (replayGamma3_mem hR hb hD o ho b hall _).mpr ⟨he, hon, rfl⟩, rfl⟩

/-- The reconstructed Γ_{i+2} count characterises cells(Γ_{i+2}). -/
theorem gammaCells2_iff_count (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D) (x : Cell) :
    GammaCells σ₀ (i + 2) x ↔ 0 < passCountOf (reconstructGamma R D).path x := by
  rw [passCount_eq hR hb hD x]
  exact gammaCell_iff _ x

/-- The record's K2 domain is the semantic K2_i. -/
theorem k2Dom_iff_actual (hR : RealisesArcs R σ₀ i) (x : Cell) : R.erase.K2Dom x ↔ K2 σ₀ i x :=
  Realises.k2_iff hR.erase_realises x

/-- **The predicate is the semantic node-(7) domain** on the recorded states. -/
theorem node7Pred_iff (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (s : LatticeHalfEdge) :
    Node7Pred R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b)) s ↔
      Node7Domain σ₀ i s.cell := by
  unfold Node7Pred Node7Domain passCount
  rw [passCount3_eq hR hb hD o ho b hall s.cell, gammaCells2_iff_count hR hb hD s.cell, k2Dom_iff_actual hR s.cell]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, h3⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, h3⟩

/-- **Exact membership at an actual return**: a context is generated iff it is a node-7 context at a
semantic node-(7) cell whose other side is the other entry-pair member of the cell's (unique) entry role
side on Γ_{i+3}. -/
theorem node7Contexts_mem_iff_actual (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (ctx : DecisionContext) :
    ctx ∈ node7Contexts R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b)) ↔
      (ctx.kind = .node7 ∧ Node7Domain σ₀ i ctx.cell ∧ ∃ s : Side, OnGamma (lapIter (i + 3) σ₀) ⟨ctx.cell, s⟩ ∧
        entryB (oddColour ctx.cell) s = true ∧ ctx.other = otherEntry ctx.cell s) := by
  rw [mem_node7Contexts]
  constructor
  · rintro ⟨s, hs, hp, rfl⟩
    obtain ⟨he, hon⟩ := (replayStates_mem_actual hR hb hD o ho b hall s).mp hs
    refine ⟨rfl, (node7Pred_iff hR hb hD o ho b hall s).mp hp, s.side, hon, ?_, rfl⟩
    show entryB (oddColour s.cell) s.side = true
    rw [← isEntry_eq']
    exact he
  · rintro ⟨hk, hdom, s, hon, hent, hother⟩
    refine ⟨⟨ctx.cell, s⟩, (replayStates_mem_actual hR hb hD o ho b hall _).mpr ⟨by rw [isEntry_eq']; exact hent, hon⟩,
      (node7Pred_iff hR hb hD o ho b hall _).mpr hdom, ?_⟩
    cases ctx with
    | mk k c oth =>
      simp only at hk hother
      subst hk
      subst hother
      rfl

/-- The other entry-pair member of an entry side `s` is neither `s` nor the mate of `s` under ANY tile: it is
an entry side, the mate of an entry side is an exit side, and the two entry sides differ. -/
theorem otherEntry_off_arc (y : Cell) (s : Side) (hent : entryB (oddColour y) s = true) (T : Configuration) :
    otherEntry y s ≠ s ∧ otherEntry y s ≠ (T y).mate s := by
  constructor
  · rcases otherEntry_pair y s hent with ⟨hs', ho⟩ | ⟨hs', ho⟩
    · rw [ho, hs']
      exact (entryPair_ne _).symm
    · rw [ho, hs']
      exact entryPair_ne _
  · intro heq
    have h1 : entryB (oddColour y) (otherEntry y s) = true := otherEntry_entry y s
    have h2 : TruchetOrientation.isEntry (⟨y, (T y).mate s⟩ : LatticeHalfEdge) =
        !TruchetOrientation.isEntry (⟨y, s⟩ : LatticeHalfEdge) :=
      TruchetOrientation.internal_entry T ⟨y, s⟩
    rw [isEntry_eq, isEntry_eq, hent, ← heq, h1] at h2
    cases h2

/-- A node-(7) cell has exactly one entry side on Γ_{i+3}, and the other entry side is off it. -/
theorem node7_role_side (σ₀ : SymbolField) (i : Nat) (y : Cell) (h : Node7Domain σ₀ i y) (s : Side)
    (hs : OnGamma (lapIter (i + 3) σ₀) ⟨y, s⟩) (hent : entryB (oddColour y) s = true) :
    ¬ OnGamma (lapIter (i + 3) σ₀) ⟨y, otherEntry y s⟩ := by
  have h1 : visitCount (lapIter (i + 3) σ₀) y = 1 := h.1
  rcases otherEntry_pair y s hent with ⟨hs', ho⟩ | ⟨hs', ho⟩
  · rw [ho]
    rcases (visitCount_one_iff _ y).mp h1 with ⟨_, hn⟩ | ⟨hn, _⟩
    · exact hn
    · exfalso
      apply hn
      rw [← hs']
      exact hs
  · rw [ho]
    rcases (visitCount_one_iff _ y).mp h1 with ⟨_, hn⟩ | ⟨hn, _⟩
    · exfalso
      apply hn
      rw [← hs']
      exact hs
    · exact hn

/-- **Every generated context is valid**: its cell is in the node-(7) domain, its role side is on Γ_{i+3}, and
its other side lies off the role arc at T_{i+3}. -/
theorem node7Contexts_valid (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (ctx : DecisionContext)
    (h : ctx ∈ node7Contexts R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))) :
    ValidContext σ₀ i ctx := by
  obtain ⟨hk, hdom, s, hon, hent, hother⟩ := (node7Contexts_mem_iff_actual hR hb hD o ho b hall ctx).mp h
  refine ⟨?_, s, ?_, ?_⟩
  · unfold DecisionContext.Domain
    rw [hk]
    exact hdom
  · unfold DecisionContext.RoleSide
    rw [hk]
    exact hon
  · show ctx.other ≠ s ∧ ctx.other ≠ (tiling (lapIter (i + 3) σ₀) ctx.cell).mate s
    rw [hother]
    exact otherEntry_off_arc ctx.cell s hent _

/-- **Every semantic node-(7) cell is represented.** -/
theorem node7Domain_represented (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (y : Cell)
    (hy : Node7Domain σ₀ i y) :
    ∃ ctx ∈ node7Contexts R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b)), ctx.cell = y := by
  have h1 : visitCount (lapIter (i + 3) σ₀) y = 1 := hy.1
  obtain ⟨p, hp_on, hp_pair⟩ : ∃ p, OnGamma (lapIter (i + 3) σ₀) ⟨y, p⟩ ∧
      (p = (entryPair (oddColour y)).1 ∨ p = (entryPair (oddColour y)).2) := by
    rcases (visitCount_one_iff _ y).mp h1 with ⟨hh, _⟩ | ⟨_, hh⟩
    · exact ⟨_, hh, Or.inl rfl⟩
    · exact ⟨_, hh, Or.inr rfl⟩
  have hpent : entryB (oddColour y) p = true := (entry_iff_pair _ p).mpr hp_pair
  refine ⟨node7Context ⟨y, p⟩, ?_, rfl⟩
  exact (node7Contexts_mem_iff_actual hR hb hD o ho b hall _).mpr ⟨rfl, hy, p, hp_on, hpent, rfl⟩

/-- **… exactly once.** -/
theorem node7Domain_unique (R : StoredArcState) (path2 : List LatticeHalfEdge) (r : ReplayResult) (y : Cell)
    (ctx ctx' : DecisionContext) (h : ctx ∈ node7Contexts R path2 r) (h' : ctx' ∈ node7Contexts R path2 r)
    (hc : ctx.cell = y) (hc' : ctx'.cell = y) : ctx = ctx' :=
  node7Contexts_unique_cell R path2 r ctx ctx' h h' (hc.trans hc'.symm)

/-- **The selected arc is the correct other arc**: at T_{i+3} the context's start is off Γ_{i+3} and off the
role arc, and — the cell being untouched by laps i, i+1, i+2 — the same holds for the T_i tile. -/
theorem node7Contexts_other_arc (hR : RealisesArcs R σ₀ i) (hb : BlockAligned σ₀) (hD : PresentsOld R D)
    (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (b : Fin (siteListOf R D).length → Nat) (hall : AllClosed (foldSites R o (siteListOf R D) b)) (ctx : DecisionContext)
    (h : ctx ∈ node7Contexts R (reconstructGamma R D).path (replayGamma3 R D (foldSites R o (siteListOf R D) b))) :
    ∃ s : Side, OnGamma (lapIter (i + 3) σ₀) ⟨ctx.cell, s⟩ ∧ ¬ OnGamma (lapIter (i + 3) σ₀) ctx.start ∧
      ctx.other ≠ s ∧ ctx.other ≠ (tiling (lapIter (i + 3) σ₀) ctx.cell).mate s ∧
      tiling (lapIter i σ₀) ctx.cell = tiling (lapIter (i + 3) σ₀) ctx.cell ∧
      ctx.other ≠ (tiling (lapIter i σ₀) ctx.cell).mate s := by
  obtain ⟨_, hdom, s, hon, hent, hother⟩ := (node7Contexts_mem_iff_actual hR hb hD o ho b hall ctx).mp h
  obtain ⟨hne1, hne2⟩ := otherEntry_off_arc ctx.cell s hent (tiling (lapIter (i + 3) σ₀))
  obtain ⟨_, hne2'⟩ := otherEntry_off_arc ctx.cell s hent (tiling (lapIter i σ₀))
  have htile : tiling (lapIter (i + 3) σ₀) ctx.cell = tiling (lapIter i σ₀) ctx.cell :=
    tile_unchanged_of_untouched σ₀ i ctx.cell (node7_extract σ₀ i ctx.cell hdom).1
  refine ⟨s, hon, ?_, ?_, ?_, htile.symm, ?_⟩
  · show ¬ OnGamma (lapIter (i + 3) σ₀) ⟨ctx.cell, ctx.other⟩
    rw [hother]
    exact node7_role_side σ₀ i ctx.cell hdom s hon hent
  · rw [hother]
    exact hne1
  · rw [hother]
    exact hne2
  · rw [hother]
    exact hne2'

end Actual

end TurmiteLean.Parity
