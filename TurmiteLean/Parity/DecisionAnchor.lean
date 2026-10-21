import TurmiteLean.Parity.Tracing

/-!
# The decision-cell anchor E

M7_PARITY_REDUCTION.md v4 §3, Lemma P2(E): at a node-(7′) decision cell the anchor value is 0 and at a
node-(11′) decision cell 1 when the traced curve K contains BOTH arcs of the cell — the other arc b and the
role arc (a_y on A_{i+2}, resp. f_z on Φ_{i+2}): the 𝒯_i curve through the role arc, which is K itself, has
that parity (Lemma P1(c), Lemma P0); mere incidence of K with the decision cell through one arc is not an
anchor. The decision bit is then p′ = 0, resp. π′ = 1 + 1 = 0.

Here the role-arc labels are extracted from the existing formula proofs as separate theorems
(`Certificate.node7_role_label`: the role arc of a node-(7) cell carries the T_i label 0, through the
companion label at T_{i+2} and P1; `Certificate.node11_role_label`: the fossil arc of a node-(11) cell
carries 1, through the fossil label at T_{i+3} and P1), instantiated on actual history
(`node7_role_history`, `node11_role_history`), and the E anchor follows by constancy along the curve
(`node7_E_history`, `node11_E_history`) with the decision bits `node7_E` (p′ = 0, the cell is not exchanged
by lap i+3) and `node11_E` (π′ = 0). Nothing assumes the role label or the bit.

The public decision context (`DecisionContext`: a node-kind tag, the decision cell, a side of its other
arc) carries only permitted geometric context; semantic validity (`ValidContext`: the existing
decision-domain premises, with the role side existential) is stated separately. E is recognised from
traversal data alone: after normalising the start to the entry side of the other arc, an entry half-edge at
the decision cell that differs from it is the entry side of the OTHER tile arc (`entry_other_arc`, a finite
table fact), which is the role arc under the validity hypotheses and the unchanged tile at T_i
(`E_recognised`); no oracle question is involved, and the directed state `e₀` itself — the return that
closes the traversal — is excluded by the inequality.
-/

namespace TurmiteLean.Parity
open Classical

/-! ## The role-arc labels, extracted from the formula proofs -/

namespace Certificate
variable {σ : SymbolField} {V : Cell → Bool}

/-- The role arc of a node-(7) decision cell carries the T_i label 0: it lies on a companion attached at the
odd lap i+2 (label 0 there, `companion_label`), transported to T_i through the untouched cell (P1). -/
theorem node7_role_label (C : Certificate σ V 1) (y : Cell) (hy : UntouchedDuring σ 3 y) (x : Cell)
    (hx1 : visitCount (lapIter 2 σ) x = 1) (hx : Exchanged (lapIter 2 σ) x) (u : Side)
    (hu : ¬ OnGamma (lapIter 2 σ) ⟨x, u⟩) (a : Side)
    (hinc : (tiling (lapIter 2 σ)).CurveConnected ⟨x, u⟩ ⟨y, a⟩) : C.τ ⟨y, a⟩ = 0 := by
  let C2 := (C.propagateIter 2).castOrigin (by decide : originIter 2 1 = 1)
  have hxu : C2.τ ⟨x, u⟩ = 0 := C2.companion_label x hx1 hx u hu
  have ha2 : (C.propagateIter 2).τ ⟨y, a⟩ = 0 := (C2.constant_on_connected hinc).symm.trans hxu
  rw [← C.iter_label 2 y (untouchedDuring_mono (by omega) hy) a]
  exact ha2

/-- The fossil arc of a node-(11) decision cell carries the T_i label 1: it lies on a fossil attached at
the even lap i+3 (label 1 there, `fossil_label`), transported to T_i through the untouched cell (P1). -/
theorem node11_role_label (C : Certificate σ V 1) (z : Cell) (hz : UntouchedDuring σ 3 z) (w : Cell)
    (hw1 : visitCount (lapIter 3 σ) w = 1) (hw : Exchanged (lapIter 3 σ) w) (u : Side)
    (hu : ¬ OnGamma (lapIter 3 σ) ⟨w, u⟩) (f : Side)
    (hinc : (tiling (lapIter 3 σ)).CurveConnected ⟨w, u⟩ ⟨z, f⟩) : C.τ ⟨z, f⟩ = 1 := by
  let C3 := (C.propagateIter 3).castOrigin (by decide : originIter 3 1 = 0)
  have hwu : C3.τ ⟨w, u⟩ = 1 := C3.fossil_label w hw1 hw u hu
  have hf3 : (C.propagateIter 3).τ ⟨z, f⟩ = 1 := (C3.constant_on_connected hinc).symm.trans hwu
  rw [← C.iter_label 3 z hz f]
  exact hf3

end Certificate

/-! ## The role-arc labels on actual history, and the anchor E -/

/-- Actual crossing parity is constant along the curves of the odd return. -/
theorem historyParity_connected (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1)
    {p q : LatticeHalfEdge} (h : (tiling (lapIter i σ₀)).CurveConnected p q) :
    historyParity σ₀ hb i p = historyParity σ₀ hb i q := by
  rw [← oddCertificate_τ σ₀ hb i hi, ← oddCertificate_τ σ₀ hb i hi]
  exact (oddCertificate σ₀ hb i hi).constant_on_connected h

/-- The role arc of a node-(7) decision cell has actual crossing parity 0 at T_i. -/
theorem node7_role_history (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1) (y : Cell)
    (h : Node7Domain σ₀ i y) (a : Side) (ha : OnGamma (lapIter (i + 3) σ₀) ⟨y, a⟩) :
    historyParity σ₀ hb i ⟨y, a⟩ = 0 := by
  obtain ⟨hy, _⟩ := node7_extract σ₀ i y h
  obtain ⟨x, u, ⟨hx1, hx, hu⟩, hinc⟩ := node7_role_arc σ₀ i y h a ha
  rw [lapIter_add i 2 σ₀] at hx1 hx hu hinc
  rw [← oddCertificate_τ σ₀ hb i hi]
  exact (oddCertificate σ₀ hb i hi).node7_role_label y hy x hx1 hx u hu a hinc

/-- The fossil arc of a node-(11) decision cell has actual crossing parity 1 at T_i. -/
theorem node11_role_history (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1) (z : Cell)
    (h : Node11Domain σ₀ i z) (f : Side) (hf : AttachedArcs σ₀ (i + 3) ⟨z, f⟩) :
    historyParity σ₀ hb i ⟨z, f⟩ = 1 := by
  obtain ⟨hz, _, _⟩ := node11_extract σ₀ i z h
  obtain ⟨w, u, ⟨hw1, hw, hu⟩, hinc⟩ := hf
  rw [lapIter_add i 3 σ₀] at hw1 hw hu hinc
  rw [← oddCertificate_τ σ₀ hb i hi]
  exact (oddCertificate σ₀ hb i hi).node11_role_label z hz w hw1 hw u hu f hinc

/-- **Anchor E at node (7).** If the T_i curve through the other arc contains the role arc, its actual
crossing parity is 0. -/
theorem node7_E_history (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1) (y : Cell)
    (h : Node7Domain σ₀ i y) (a : Side) (ha : OnGamma (lapIter (i + 3) σ₀) ⟨y, a⟩) (b : Side)
    (hab : (tiling (lapIter i σ₀)).CurveConnected ⟨y, b⟩ ⟨y, a⟩) : historyParity σ₀ hb i ⟨y, b⟩ = 0 :=
  (historyParity_connected σ₀ hb i hi hab).trans (node7_role_history σ₀ hb i hi y h a ha)

/-- **Anchor E at node (11).** If the T_i curve through the other arc contains the fossil arc, its actual
crossing parity is 1. -/
theorem node11_E_history (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1) (z : Cell)
    (h : Node11Domain σ₀ i z) (f : Side) (hf : AttachedArcs σ₀ (i + 3) ⟨z, f⟩) (b : Side)
    (hfb : (tiling (lapIter i σ₀)).CurveConnected ⟨z, b⟩ ⟨z, f⟩) : historyParity σ₀ hb i ⟨z, b⟩ = 1 :=
  (historyParity_connected σ₀ hb i hi hfb).trans (node11_role_history σ₀ hb i hi z h f hf)

/-- **Node (7′) by E**: p′(y) = 0 and lap i+3 does not exchange y. -/
theorem node7_E (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1) (y : Cell)
    (h : Node7Domain σ₀ i y) (a : Side) (ha : OnGamma (lapIter (i + 3) σ₀) ⟨y, a⟩) (b : Side) (hb1 : b ≠ a)
    (hb2 : b ≠ (tiling (lapIter (i + 3) σ₀) y).mate a)
    (hab : (tiling (lapIter i σ₀)).CurveConnected ⟨y, b⟩ ⟨y, a⟩) :
    parity (lapIter (i + 3) σ₀ y) = 0 ∧ ¬ ExchangeSet σ₀ (i + 3) y := by
  have h0 := node7_E_history σ₀ hb i hi y h a ha b hab
  constructor
  · rw [node7_history σ₀ hb i hi y h a ha b hb1 hb2, h0]
  · rw [node7_exchange_history σ₀ hb i hi y h a ha b hb1 hb2, h0]
    decide

/-- **Node (11′) by E**: π′(z) = 1 + 1 = 0. -/
theorem node11_E (σ₀ : SymbolField) (hb : BlockAligned σ₀) (i : Nat) (hi : i % 2 = 1) (z : Cell)
    (h : Node11Domain σ₀ i z) (f : Side) (hf : AttachedArcs σ₀ (i + 3) ⟨z, f⟩) (b : Side) (hb1 : b ≠ f)
    (hb2 : b ≠ (tiling (lapIter (i + 3) σ₀) z).mate f)
    (hfb : (tiling (lapIter i σ₀)).CurveConnected ⟨z, b⟩ ⟨z, f⟩) :
    parity (lapIter (i + 2) σ₀ z) = 0 := by
  rw [node11_history σ₀ hb i hi z h f hf b hb1 hb2, node11_E_history σ₀ hb i hi z h f hf b hfb]
  decide

/-! ## The public decision context and its semantic validity -/

/-- The node kind: node (7′) or node (11′). -/
inductive NodeKind where
  | node7
  | node11
  deriving DecidableEq

/-- The decision bit carried by the curve value v: p′ = v at node (7′), π′ = 1 + v at node (11′). -/
def NodeKind.bitOf : NodeKind → Parity → Parity
  | .node7, v => v
  | .node11, v => 1 + v

/-- The E value of the curve: 0 at node (7′), 1 at node (11′). -/
def NodeKind.eValue : NodeKind → Parity
  | .node7 => 0
  | .node11 => 1

/-- The public decision context: the node kind, the decision cell and a side of its other arc — the
starting half-edge of the trace. No role side, no label, no value. -/
structure DecisionContext where
  kind : NodeKind
  cell : Cell
  other : Side

/-- The starting half-edge: the named other arc of the decision cell. -/
def DecisionContext.start (ctx : DecisionContext) : LatticeHalfEdge := ⟨ctx.cell, ctx.other⟩

/-- The decision domain of the context's kind. -/
def DecisionContext.Domain (σ₀ : SymbolField) (i : Nat) (ctx : DecisionContext) : Prop :=
  match ctx.kind with
  | .node7 => Node7Domain σ₀ i ctx.cell
  | .node11 => Node11Domain σ₀ i ctx.cell

/-- A role side: an arc side of the decision cell on Γ_{i+3} (node 7) or on a lap-(i+3) fossil (node 11). -/
def DecisionContext.RoleSide (σ₀ : SymbolField) (i : Nat) (ctx : DecisionContext) (r : Side) : Prop :=
  match ctx.kind with
  | .node7 => OnGamma (lapIter (i + 3) σ₀) ⟨ctx.cell, r⟩
  | .node11 => AttachedArcs σ₀ (i + 3) ⟨ctx.cell, r⟩

/-- The named other side lies off the arc of r (at T_{i+3}, the time of the existing formula premises). -/
def DecisionContext.OtherArc (σ₀ : SymbolField) (i : Nat) (ctx : DecisionContext) (r : Side) : Prop :=
  ctx.other ≠ r ∧ ctx.other ≠ (tiling (lapIter (i + 3) σ₀) ctx.cell).mate r

/-- Semantic validity of a decision context at the return i: the decision-domain membership and a role side
off whose arc the named other side lies — exactly the premises of `node7_history`/`node11_history`. -/
def ValidContext (σ₀ : SymbolField) (i : Nat) (ctx : DecisionContext) : Prop :=
  ctx.Domain σ₀ i ∧ ∃ r, ctx.RoleSide σ₀ i r ∧ ctx.OtherArc σ₀ i r

/-- The decision parity the formulas compute: p′ (the T_{i+3} parity) at node 7, π′ (the T_{i+2} parity) at
node 11. -/
noncomputable def decisionParity (σ₀ : SymbolField) (i : Nat) (ctx : DecisionContext) : Parity :=
  match ctx.kind with
  | .node7 => parity (lapIter (i + 3) σ₀ ctx.cell)
  | .node11 => parity (lapIter (i + 2) σ₀ ctx.cell)

namespace ValidContext
variable {σ₀ : SymbolField} {i : Nat} {ctx : DecisionContext}

/-- A valid context's cell is untouched by laps i, i+1, i+2. -/
theorem untouched (hv : ValidContext σ₀ i ctx) : UntouchedDuring (lapIter i σ₀) 3 ctx.cell := by
  obtain ⟨hd, _⟩ := hv
  unfold DecisionContext.Domain at hd
  cases hk : ctx.kind
  · rw [hk] at hd
    exact (node7_extract σ₀ i ctx.cell hd).1
  · rw [hk] at hd
    exact (node11_extract σ₀ i ctx.cell hd).1

/-- A valid context's cell is off K2, so its start is off Γ_i: the traced curve is not the origin curve. -/
theorem start_off_gamma (hv : ValidContext σ₀ i ctx) : ¬ OnGamma (lapIter i σ₀) ctx.start := by
  obtain ⟨hd, _⟩ := hv
  unfold DecisionContext.Domain at hd
  intro hg
  cases hk : ctx.kind
  · rw [hk] at hd
    exact hd.2.2 (Or.inl ⟨ctx.other, hg⟩)
  · rw [hk] at hd
    exact hd.2 (Or.inl ⟨ctx.other, hg⟩)

/-- The tile of the decision cell is the same at T_i and T_{i+3}. -/
theorem tile_eq (hv : ValidContext σ₀ i ctx) :
    tiling (lapIter (i + 3) σ₀) ctx.cell = tiling (lapIter i σ₀) ctx.cell :=
  tile_unchanged_of_untouched σ₀ i ctx.cell hv.untouched

/-- **The decision formulas, in context**: the decision parity is the kind's bit of the actual crossing
parity of the start (p′ = τ, π′ = 1 + τ). -/
theorem decisionParity_eq (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hv : ValidContext σ₀ i ctx) :
    decisionParity σ₀ i ctx = ctx.kind.bitOf (historyParity σ₀ hb i ctx.start) := by
  obtain ⟨hd, r, hr, ho⟩ := hv
  unfold DecisionContext.Domain at hd
  unfold DecisionContext.RoleSide at hr
  unfold decisionParity NodeKind.bitOf
  cases hk : ctx.kind
  · rw [hk] at hd hr
    exact node7_history σ₀ hb i hi ctx.cell hd r hr ctx.other ho.1 ho.2
  · rw [hk] at hd hr
    exact node11_history σ₀ hb i hi ctx.cell hd r hr ctx.other ho.1 ho.2

/-- **Anchor E, in context**: if the traced curve contains a role arc, the start's actual crossing parity is
the kind's E value. -/
theorem E_history (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hv : ValidContext σ₀ i ctx) (r : Side)
    (hr : ctx.RoleSide σ₀ i r) (hab : (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨ctx.cell, r⟩) :
    historyParity σ₀ hb i ctx.start = ctx.kind.eValue := by
  obtain ⟨hd, _⟩ := hv
  unfold DecisionContext.Domain at hd
  unfold DecisionContext.RoleSide at hr
  unfold NodeKind.eValue
  cases hk : ctx.kind
  · rw [hk] at hd hr
    exact node7_E_history σ₀ hb i hi ctx.cell hd r hr ctx.other hab
  · rw [hk] at hd hr
    exact node11_E_history σ₀ hb i hi ctx.cell hd r hr ctx.other hab

/-- The decision bit by E: p′ = 0 at node 7, π′ = 1 + 1 = 0 at node 11. -/
theorem E_bit (hb : BlockAligned σ₀) (hi : i % 2 = 1) (hv : ValidContext σ₀ i ctx) (r : Side)
    (hr : ctx.RoleSide σ₀ i r) (hab : (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨ctx.cell, r⟩) :
    decisionParity σ₀ i ctx = 0 := by
  rw [hv.decisionParity_eq hb hi, hv.E_history hb hi r hr hab]
  cases ctx.kind <;> decide

end ValidContext

/-! ## Recognising E from public traversal data -/

/-- The local geometric fact: at a cell of the given colour and tile, an entry side other than the entry
side of the arc of `b` is the entry side of the arc of any `a` on the other arc. -/
theorem entry_other_arc (odd : Bool) (t : Tile) (b a s : Side) (hab : a ≠ b) (ham : a ≠ t.mate b)
    (hs : entryB odd s = true) (hne : s ≠ arcEntry odd t b) : s = arcEntry odd t a := by
  cases odd <;> cases t <;> cases b <;> cases a <;> cases s <;> revert hab ham hs hne <;> decide

/-- The entry side of an arc is curve-connected to every side of the arc. -/
theorem arcEntry_connected (σ : SymbolField) (x : Cell) (a : Side) :
    (tiling σ).CurveConnected ⟨x, arcEntry (oddColour x) (tiling σ x) a⟩ ⟨x, a⟩ := by
  rcases arcEntry_mem (oddColour x) (tiling σ x) a with h | h
  · rw [h]
    exact .refl _
  · rw [h]
    have := (AlternatingGraph.Connected.refl (G := (tiling σ).curveGraph) ⟨x, (tiling σ x).mate a⟩).repairing
    change (tiling σ).CurveConnected ⟨x, (tiling σ x).mate a⟩ ⟨x, (tiling σ x).mate ((tiling σ x).mate a)⟩ at this
    rw [Tile.mate_involutive] at this
    exact this

/-- Under a correct rotor oracle the normalised start is the entry side of the start's arc in the actual
tiling. -/
theorem normalise_eq_arcEntry {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} (hR : RealisesArcs R σ₀ i)
    (hb : BlockAligned σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (p : LatticeHalfEdge) :
    normalise R o p = ⟨p.cell, arcEntry (oddColour p.cell) (tiling (lapIter i σ₀) p.cell) p.side⟩ := by
  unfold normalise arcEntry
  rw [lookupTiling_eq hR hb o ho, isEntry_eq' p]
  by_cases h : entryB (oddColour p.cell) p.side = true
  · simp only [h, ↓reduceIte]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    rfl

/-- **E recognition.** For a valid context, under a correct rotor oracle, an entry half-edge at the decision
cell on the traced curve that differs from the normalised start lies on the role arc; so the traced curve
contains a role arc. No oracle question is involved beyond those of the traversal that reached the state. -/
theorem E_recognised {R : StoredArcState} {σ₀ : SymbolField} {i : Nat} (hR : RealisesArcs R σ₀ i)
    (hb : BlockAligned σ₀) (o : {c : Cell // ¬ R.Material c} → Rotor) (ho : RotorOracleCorrect σ₀ hb i R o)
    (ctx : DecisionContext) (hv : ValidContext σ₀ i ctx) (e : LatticeHalfEdge)
    (he : TruchetOrientation.isEntry e = true) (hcell : e.cell = ctx.cell)
    (hne : e ≠ normalise R o ctx.start) (hconn : (tiling (lapIter i σ₀)).CurveConnected ctx.start e) :
    ∃ r, ctx.RoleSide σ₀ i r ∧ ctx.OtherArc σ₀ i r ∧
      (tiling (lapIter i σ₀)).CurveConnected ctx.start ⟨ctx.cell, r⟩ := by
  have ht := hv.tile_eq
  obtain ⟨_, r, hr, ho'⟩ := hv
  refine ⟨r, hr, ho', ?_⟩
  obtain ⟨c, s⟩ := e
  simp only at hcell
  subst hcell
  rw [isEntry_eq'] at he
  simp only at he
  rw [normalise_eq_arcEntry hR hb o ho ctx.start] at hne
  have hne' : s ≠ arcEntry (oddColour ctx.cell) (tiling (lapIter i σ₀) ctx.cell) ctx.other := by
    intro hs
    apply hne
    rw [hs]
    rfl
  have hab : r ≠ ctx.other := fun h => ho'.1 h.symm
  have ham : r ≠ (tiling (lapIter i σ₀) ctx.cell).mate ctx.other := by
    intro h
    apply ho'.2
    rw [ht, h, Tile.mate_involutive]
  have hs := entry_other_arc (oddColour ctx.cell) (tiling (lapIter i σ₀) ctx.cell) ctx.other r s hab ham he hne'
  have h1 : (tiling (lapIter i σ₀)).CurveConnected ⟨ctx.cell, s⟩ ⟨ctx.cell, r⟩ := by
    rw [hs]
    exact arcEntry_connected _ ctx.cell r
  exact (tiling (lapIter i σ₀)).curveGraph.connected_trans hconn h1

end TurmiteLean.Parity
