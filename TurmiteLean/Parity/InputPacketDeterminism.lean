import TurmiteLean.Parity.InputPackets

/-!
# Footprint determinism for a fixed packet: the independently decoded fields are the reviewed transports

One stage at a record R with presentation D, two oracle pairs (o, ov) and (o₂, ov₂), and ONE packet. Each execution
decodes the packet itself, against the domains it generates. Agreement of the second pair is required only with the
FIRST execution's recorded questions — its packet footprint; nothing is assumed about the second execution's decoded
fields, and no agreement at an unqueried cell.

* **In order, phase by phase** (`stage7_det`, `stageW7_det`, `stage9_det`, `stage11_det`, `stageW11_det`): equal
  node-(6) wrapper output and preparation from the node-(6) questions (`node6Q_det`, `node7_prepare_det`), hence the
  same gate and equal generated contexts (`node7_contexts_det`) BEFORE the node-(7) budgets are read, the second
  execution's decoded budgets then being the reviewed `transportBudgets` of the first's (`decodeList_transportBudgets`);
  equal schedules from the preparation's questions (`scheduleD_det`) BEFORE the vector is read, decoded as the reviewed
  `transportVec` (`decodeList_transportVec`); equal completed fold, node-(7) run and node-(8) output
  (`node7Run_det_of`), the same gate, equal sites and budgets decoded as the reviewed `transportSites`
  (`decodeList_transportSites`); equal node-(9) and node-(10) outputs (`node9_det_of`, `node10_det_of`), the same
  gate, equal node-(11) contexts, schedule, fold, run and assembly (`node11Run_det_of`). Every packet-shape failure is
  met at the same phase with the same generated and supplied lengths, every pipeline stop at the same gate.
* **The stage** (`stageRun_det`): equal observable outcomes (`StageOutcome.forget`) — the same branch, failure
  information, captured results, run, assembly, interpreted state and footprint (`stageRun_det_spec`).
* **The lemma that replaces `hin`** (`stageRun_det_inputs`): when the first execution decodes `s`, the second decodes
  exactly `s.transportAlong o₂ ov₂ hu`, the reviewed explicit transport along the derived equalities — proved from
  the invariance of the canonical packet under transport (`StageInputs.toPacket_transport`) and the canonical
  correspondence (`stageRun_toPacket`); not assumed.
-/

namespace TurmiteLean.Parity
open Classical

section PhaseDet
variable (R : StoredArcState) (D : List Cell) (o o₂ : {c : Cell // ¬ R.Material c} → Rotor)
  (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool) (pk : InputPacket)

/-- (Last phase.) With the earlier captures equal and the earlier decoded fields the reviewed transports: equal
node-(11) items, schedules from the preparation's questions BEFORE the node-(11) vector is read, the vector decoded
as the reviewed `transportVec`, equal completed fold, run and assembly — or the same vector mismatch. -/
theorem stageW11_det (b : Fin (siteListOf R D).length → Nat) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat)
    (b11 : Fin (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length → Nat)
    (e7 : node7ContextsOf R D o₂ b = node7ContextsOf R D o b)
    (s7 : scheduleD R o₂ ov₂ (node7Items R D o₂ b (transportBudgets e7 b7)) = scheduleD R o ov (node7Items R D o b b7))
    (e9 : node9Sites R D o₂ b ov₂ (transportBudgets e7 b7) (transportVec s7 w) = node9Sites R D o b ov b7 w)
    (h10 : node10Run R D o₂ b ov₂ (transportBudgets e7 b7) (transportVec s7 w) (transportSites e9 b9) =
      node10Run R D o b ov b7 w b9)
    (hc10 : capture10 R D o₂ ov₂ b (transportBudgets e7 b7) (transportVec s7 w) (transportSites e9 b9) =
      capture10 R D o ov b b7 w b9)
    (hu : ∀ q, Event.query q ∈ (stageW11 R D o ov pk b b7 w b9 b11).footprint → q.AgreesWith R o₂ ov₂) :
    (stageW11 R D o₂ ov₂ pk b (transportBudgets e7 b7) (transportVec s7 w) (transportSites e9 b9)
        (transportBudgets (congrArg (node11ContextsOf R D) h10) b11)).forget =
      (stageW11 R D o ov pk b b7 w b9 b11).forget := by
  have hi : node11Items R D (node10Run R D o₂ b ov₂ (transportBudgets e7 b7) (transportVec s7 w) (transportSites e9 b9))
      (transportBudgets (congrArg (node11ContextsOf R D) h10) b11) = node11Items R D (node10Run R D o b ov b7 w b9) b11 :=
    itemsOf_transport (congrArg (node11ContextsOf R D) h10) b11
  have hpre := stageW11_prefix R D o ov pk b b7 w b9 b11
  have hprep11 : ∀ q, Event.query q ∈ prepFootprint R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) →
      q.AgreesWith R o₂ ov₂ :=
    fun q hq => hu q (hpre.subset (List.mem_append_right _ hq))
  have s11 : scheduleD R o₂ ov₂ (node11Items R D (node10Run R D o₂ b ov₂ (transportBudgets e7 b7) (transportVec s7 w)
      (transportSites e9 b9)) (transportBudgets (congrArg (node11ContextsOf R D) h10) b11)) =
      scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) := by
    rw [hi]
    exact scheduleD_det R o o₂ ov ov₂ _ hprep11
  have hfp : node11PrepFootprint R D o₂ ov₂ (node10Run R D o₂ b ov₂ (transportBudgets e7 b7) (transportVec s7 w)
      (transportSites e9 b9)) (transportBudgets (congrArg (node11ContextsOf R D) h10) b11) =
      node11PrepFootprint R D o ov (node10Run R D o b ov b7 w b9) b11 := by
    unfold node11PrepFootprint
    rw [hi]
    exact prepFootprint_det R o o₂ ov ov₂ _ hprep11
  have hc11 : capture11 R D o₂ ov₂ b (transportBudgets e7 b7) (transportVec s7 w) (transportSites e9 b9)
      (transportBudgets (congrArg (node11ContextsOf R D) h10) b11) = capture11 R D o ov b b7 w b9 b11 := by
    unfold capture11
    rw [hc10, s11, hfp]
  cases hd : decodeList pk.w11 (cdim (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))) with
  | none =>
    have hd2 := decodeList_cast_none pk.w11 (congrArg cdim s11) hd
    rw [stageW11_of_mismatch R D o₂ ov₂ pk _ _ _ _ _ hd2, stageW11_of_mismatch R D o ov pk b b7 w b9 b11 hd]
    show StageOutcome.mismatchW11 _ _ _ = StageOutcome.mismatchW11 _ _ _
    rw [hc11, s11]
  | some w11 =>
    have hd2 := decodeList_transportVec s11 pk.w11 w11 hd
    rw [stageW11_of_decoded R D o₂ ov₂ pk _ _ _ _ _ _ hd2, stageW11_of_decoded R D o ov pk b b7 w b9 b11 w11 hd] at *
    have hfold11 : ∀ ev ∈ (compressedFold R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) w11).2.2,
        ev.AgreesWith R o₂ ov₂ (decode (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11))
          (expand (scheduleD R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11)) w11)) := by
      intro ev hev
      cases ev with
      | query q =>
        apply hu q
        exact List.mem_append_right _ (compressedFold11_mem_run R o ov D _ b11 w11 _ hev)
      | input req v =>
        exact (foldDX_input_value R o ov _ (node11Items R D (node10Run R D o b ov b7 w b9) b11) CurveCache.empty req v hev).symm
    have hcf : compressedFold R o₂ ov₂ (node11Items R D (node10Run R D o₂ b ov₂ (transportBudgets e7 b7)
        (transportVec s7 w) (transportSites e9 b9)) (transportBudgets (congrArg (node11ContextsOf R D) h10) b11))
        (transportVec s11 w11) = compressedFold R o ov (node11Items R D (node10Run R D o b ov b7 w b9) b11) w11 := by
      unfold compressedFold
      rw [transport_expand_decode s11 w11, hi]
      exact foldDX_det R o o₂ ov ov₂ _ _ _ CurveCache.empty hfold11
    have hres : node11RunOf R D o₂ b ov₂ (transportBudgets e7 b7) (transportVec s7 w) (transportSites e9 b9)
        (transportBudgets (congrArg (node11ContextsOf R D) h10) b11) (transportVec s11 w11) =
        node11RunOf R D o b ov b7 w b9 b11 w11 :=
      node11Run_det_of R D o o₂ ov ov₂ _ _ (congrArg (node11Prepare R D) h10) b11 (congrArg (node11ContextsOf R D) h10)
        s11 w11 hcf
    show StageOutcome.completed () _ _ _ = StageOutcome.completed () _ _ _
    rw [hc11, hres]

/-- (Node-(11) gate.) Equal node-(9) and node-(10) outputs from their questions, the same gate, equal node-(11)
contexts BEFORE the node-(11) budgets are read, the budgets decoded as the reviewed `transportBudgets`. -/
theorem stage11_det (b : Fin (siteListOf R D).length → Nat) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (b9 : Fin (node9Sites R D o b ov b7 w).length → Nat)
    (e7 : node7ContextsOf R D o₂ b = node7ContextsOf R D o b)
    (s7 : scheduleD R o₂ ov₂ (node7Items R D o₂ b (transportBudgets e7 b7)) = scheduleD R o ov (node7Items R D o b b7))
    (e9 : node9Sites R D o₂ b ov₂ (transportBudgets e7 b7) (transportVec s7 w) = node9Sites R D o b ov b7 w)
    (hout8 : node8Of R D o₂ b ov₂ (transportBudgets e7 b7) (transportVec s7 w) = node8Of R D o b ov b7 w)
    (hc8 : capture8 R D o₂ ov₂ b (transportBudgets e7 b7) (transportVec s7 w) = capture8 R D o ov b b7 w)
    (hu : ∀ q, Event.query q ∈ (stage11 R D o ov pk b b7 w b9).footprint → q.AgreesWith R o₂ ov₂) :
    (stage11 R D o₂ ov₂ pk b (transportBudgets e7 b7) (transportVec s7 w) (transportSites e9 b9)).forget =
      (stage11 R D o ov pk b b7 w b9).forget := by
  have hpre := stage11_prefix R D o ov pk b b7 w b9
  have h9 : ∀ q ∈ (node9Run R D o b ov b7 w b9).transcript, q.AgreesRotor R o₂ := by
    intro q hq
    apply Query.agreesRotor_of_agreesWith R o₂ ov₂ q
    apply hu q
    apply hpre.subset
    show Event.query q ∈ node10Chronological R D o b ov b7 w b9
    unfold node10Chronological node9Chronological
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hq))
  have hrun9 : node9Run R D o₂ b ov₂ (transportBudgets e7 b7) (transportVec s7 w) (transportSites e9 b9) =
      node9Run R D o b ov b7 w b9 :=
    node9_det_of R D o o₂ _ _ hout8 b9 h9
  have h10 : ∀ q ∈ (node10Run R D o b ov b7 w b9).transcript, q.AgreesVis R ov₂ := by
    intro q hq
    apply Query.agreesVis_of_agreesWith R o₂ ov₂ q
    apply hu q
    apply hpre.subset
    show Event.query q ∈ node10Chronological R D o b ov b7 w b9
    unfold node10Chronological
    exact List.mem_append_right _ (List.mem_map_of_mem hq)
  have hrun10 : node10Run R D o₂ b ov₂ (transportBudgets e7 b7) (transportVec s7 w) (transportSites e9 b9) =
      node10Run R D o b ov b7 w b9 :=
    node10_det_of R D ov ov₂ _ _ hrun9 h10
  have hc10 : capture10 R D o₂ ov₂ b (transportBudgets e7 b7) (transportVec s7 w) (transportSites e9 b9) =
      capture10 R D o ov b b7 w b9 := by
    unfold capture10
    rw [hc8, hrun9, hrun10]
  cases hr : (node11Prepare R D (node10Run R D o b ov b7 w b9)).isReady
  · have hr2 : (node11Prepare R D (node10Run R D o₂ b ov₂ (transportBudgets e7 b7) (transportVec s7 w)
        (transportSites e9 b9))).isReady = false := by
      rw [hrun10]
      exact hr
    rw [stage11_of_not_ready R D o₂ ov₂ pk _ _ _ _ hr2, stage11_of_not_ready R D o ov pk b b7 w b9 hr]
    show StageOutcome.stopped11 _ = StageOutcome.stopped11 _
    rw [hc10]
  · have hr2 : (node11Prepare R D (node10Run R D o₂ b ov₂ (transportBudgets e7 b7) (transportVec s7 w)
        (transportSites e9 b9))).isReady = true := by
      rw [hrun10]
      exact hr
    cases hd : decodeList pk.b11 (node11ContextsOf R D (node10Run R D o b ov b7 w b9)).length with
    | none =>
      have hd2 := decodeList_cast_none pk.b11 (congrArg List.length (congrArg (node11ContextsOf R D) hrun10)) hd
      rw [stage11_of_mismatch R D o₂ ov₂ pk _ _ _ _ hr2 hd2, stage11_of_mismatch R D o ov pk b b7 w b9 hr hd]
      show StageOutcome.mismatch11 _ _ _ = StageOutcome.mismatch11 _ _ _
      rw [hc10, hrun10]
    | some b11 =>
      have hd2 := decodeList_transportBudgets (congrArg (node11ContextsOf R D) hrun10) pk.b11 b11 hd
      rw [stage11_of_decoded R D o₂ ov₂ pk _ _ _ _ _ hr2 hd2, stage11_of_decoded R D o ov pk b b7 w b9 b11 hr hd]
      rw [stage11_of_decoded R D o ov pk b b7 w b9 b11 hr hd] at hu
      exact stageW11_det R D o o₂ ov ov₂ pk b b7 w b9 b11 e7 s7 e9 hrun10 hc10 hu

/-- (Node-(9) gate.) Equal completed fold from its events (the vector decoded as the reviewed transport), equal
node-(7) run and node-(8) output, the same gate, equal sites BEFORE the node-(9) budgets are read, the budgets
decoded as the reviewed `transportSites`. -/
theorem stage9_det (b : Fin (siteListOf R D).length → Nat) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (w : Fin (cdim (scheduleD R o ov (node7Items R D o b b7))) → Parity)
    (e7 : node7ContextsOf R D o₂ b = node7ContextsOf R D o b)
    (s7 : scheduleD R o₂ ov₂ (node7Items R D o₂ b (transportBudgets e7 b7)) = scheduleD R o ov (node7Items R D o b b7))
    (hprep : node7Prepare R D o₂ b = node7Prepare R D o b)
    (hc7 : capture7 R D o₂ ov₂ b (transportBudgets e7 b7) = capture7 R D o ov b b7)
    (hu : ∀ q, Event.query q ∈ (stage9 R D o ov pk b b7 w).footprint → q.AgreesWith R o₂ ov₂) :
    (stage9 R D o₂ ov₂ pk b (transportBudgets e7 b7) (transportVec s7 w)).forget = (stage9 R D o ov pk b b7 w).forget := by
  have hpre := stage9_prefix R D o ov pk b b7 w
  have hi7 : node7Items R D o₂ b (transportBudgets e7 b7) = node7Items R D o b b7 := itemsOf_transport e7 b7
  have hfold : ∀ ev ∈ (compressedFold R o ov (node7Items R D o b b7) w).2.2,
      ev.AgreesWith R o₂ ov₂ (decode (scheduleD R o ov (node7Items R D o b b7))
        (expand (scheduleD R o ov (node7Items R D o b b7)) w)) := by
    intro ev hev
    cases ev with
    | query q =>
      apply hu q
      apply hpre.subset
      exact List.mem_append_right _ (compressedFold7_mem_run R o ov D b b7 w _ hev)
    | input req v =>
      exact (foldDX_input_value R o ov _ (node7Items R D o b b7) CurveCache.empty req v hev).symm
  have hcf : compressedFold R o₂ ov₂ (node7Items R D o₂ b (transportBudgets e7 b7)) (transportVec s7 w) =
      compressedFold R o ov (node7Items R D o b b7) w := by
    unfold compressedFold
    rw [transport_expand_decode s7 w, hi7]
    exact foldDX_det R o o₂ ov ov₂ _ _ _ CurveCache.empty hfold
  have hrun7 : node7Run R D o₂ b ov₂ (transportBudgets e7 b7) (transportVec s7 w) = node7Run R D o b ov b7 w :=
    node7Run_det_of R D o o₂ b ov ov₂ b7 e7 s7 hprep w hcf
  have hout8 : node8Of R D o₂ b ov₂ (transportBudgets e7 b7) (transportVec s7 w) = node8Of R D o b ov b7 w :=
    congrArg node8 hrun7
  have hc8 : capture8 R D o₂ ov₂ b (transportBudgets e7 b7) (transportVec s7 w) = capture8 R D o ov b b7 w := by
    unfold capture8
    rw [hc7, hrun7, hout8]
  cases hc : (node8Of R D o b ov b7 w).isComplete
  · have hc2 : (node8Of R D o₂ b ov₂ (transportBudgets e7 b7) (transportVec s7 w)).isComplete = false := by
      rw [hout8]
      exact hc
    rw [stage9_of_not_complete R D o₂ ov₂ pk _ _ _ hc2, stage9_of_not_complete R D o ov pk b b7 w hc]
    show StageOutcome.stopped8 _ = StageOutcome.stopped8 _
    rw [hc8]
  · have hc2 : (node8Of R D o₂ b ov₂ (transportBudgets e7 b7) (transportVec s7 w)).isComplete = true := by
      rw [hout8]
      exact hc
    have e9 : node9Sites R D o₂ b ov₂ (transportBudgets e7 b7) (transportVec s7 w) = node9Sites R D o b ov b7 w :=
      congrArg Node8Output.sites hout8
    cases hd : decodeList pk.b9 (node9Sites R D o b ov b7 w).length with
    | none =>
      have hd2 := decodeList_cast_none pk.b9 (congrArg List.length e9) hd
      rw [stage9_of_mismatch R D o₂ ov₂ pk _ _ _ hc2 hd2, stage9_of_mismatch R D o ov pk b b7 w hc hd]
      show StageOutcome.mismatch9 _ _ _ = StageOutcome.mismatch9 _ _ _
      rw [hc8, e9]
    | some b9 =>
      have hd2 := decodeList_transportSites e9 pk.b9 b9 hd
      rw [stage9_of_decoded R D o₂ ov₂ pk _ _ _ _ hc2 hd2, stage9_of_decoded R D o ov pk b b7 w b9 hc hd]
      rw [stage9_of_decoded R D o ov pk b b7 w b9 hc hd] at hu
      exact stage11_det R D o o₂ ov ov₂ pk b b7 w b9 e7 s7 e9 hout8 hc8 hu

/-- (Node-(7) vector.) Equal schedules from the preparation's questions BEFORE the vector is read; the vector
decoded as the reviewed `transportVec`. -/
theorem stageW7_det (b : Fin (siteListOf R D).length → Nat) (b7 : Fin (node7ContextsOf R D o b).length → Nat)
    (e7 : node7ContextsOf R D o₂ b = node7ContextsOf R D o b)
    (hprep : node7Prepare R D o₂ b = node7Prepare R D o b)
    (hc6 : capture6 R D o₂ b = capture6 R D o b)
    (hu : ∀ q, Event.query q ∈ (stageW7 R D o ov pk b b7).footprint → q.AgreesWith R o₂ ov₂) :
    (stageW7 R D o₂ ov₂ pk b (transportBudgets e7 b7)).forget = (stageW7 R D o ov pk b b7).forget := by
  have hpre := stageW7_prefix R D o ov pk b b7
  have hi7 : node7Items R D o₂ b (transportBudgets e7 b7) = node7Items R D o b b7 := itemsOf_transport e7 b7
  have hprep7 : ∀ q, Event.query q ∈ prepFootprint R o ov (node7Items R D o b b7) → q.AgreesWith R o₂ ov₂ :=
    fun q hq => hu q (hpre.subset (List.mem_append_right _ hq))
  have s7 : scheduleD R o₂ ov₂ (node7Items R D o₂ b (transportBudgets e7 b7)) = scheduleD R o ov (node7Items R D o b b7) := by
    rw [hi7]
    exact scheduleD_det R o o₂ ov ov₂ _ hprep7
  have hfp7 : node7PrepFootprint R D o₂ b ov₂ (transportBudgets e7 b7) = node7PrepFootprint R D o b ov b7 := by
    unfold node7PrepFootprint
    rw [hi7]
    exact prepFootprint_det R o o₂ ov ov₂ _ hprep7
  have hc7 : capture7 R D o₂ ov₂ b (transportBudgets e7 b7) = capture7 R D o ov b b7 := by
    unfold capture7
    rw [hc6, s7, hfp7]
  cases hd : decodeList pk.w (cdim (scheduleD R o ov (node7Items R D o b b7))) with
  | none =>
    have hd2 := decodeList_cast_none pk.w (congrArg cdim s7) hd
    rw [stageW7_of_mismatch R D o₂ ov₂ pk _ _ hd2, stageW7_of_mismatch R D o ov pk b b7 hd]
    show StageOutcome.mismatchW7 _ _ _ = StageOutcome.mismatchW7 _ _ _
    rw [hc7, s7]
  | some w =>
    have hd2 := decodeList_transportVec s7 pk.w w hd
    rw [stageW7_of_decoded R D o₂ ov₂ pk _ _ _ hd2, stageW7_of_decoded R D o ov pk b b7 w hd]
    rw [stageW7_of_decoded R D o ov pk b b7 w hd] at hu
    exact stage9_det R D o o₂ ov ov₂ pk b b7 w e7 s7 hprep hc7 hu

/-- (Node-(7) gate.) Equal node-(6) output and preparation from the node-(6) questions, the same gate, equal
generated contexts BEFORE the node-(7) budgets are read; the budgets decoded as the reviewed `transportBudgets`. -/
theorem stage7_det (b : Fin (siteListOf R D).length → Nat)
    (hu : ∀ q, Event.query q ∈ (stage7 R D o ov pk b).footprint → q.AgreesWith R o₂ ov₂) :
    (stage7 R D o₂ ov₂ pk b).forget = (stage7 R D o ov pk b).forget := by
  have hpre := stage7_prefix R D o ov pk b
  have h6 : ∀ q ∈ (node6Q R D o b).2, q.AgreesWith R o₂ ov₂ :=
    fun q hq => hu q (hpre.subset (List.mem_map_of_mem hq))
  have hn6 : node6Q R D o₂ b = node6Q R D o b :=
    node6Q_det R D o o₂ b (fun q hq => Query.agreesRotor_of_agreesWith R o₂ ov₂ q (h6 q hq))
  have hprep : node7Prepare R D o₂ b = node7Prepare R D o b := node7_prepare_det R D o o₂ b ov₂ h6
  have hc6 : capture6 R D o₂ b = capture6 R D o b := by
    unfold capture6
    rw [hn6, hprep]
  cases hr : (node7Prepare R D o b).isReady
  · have hr2 : (node7Prepare R D o₂ b).isReady = false := by
      rw [hprep]
      exact hr
    rw [stage7_of_not_ready R D o₂ ov₂ pk b hr2, stage7_of_not_ready R D o ov pk b hr]
    show StageOutcome.stopped7 _ = StageOutcome.stopped7 _
    rw [hc6]
  · have hr2 : (node7Prepare R D o₂ b).isReady = true := by
      rw [hprep]
      exact hr
    have e7 : node7ContextsOf R D o₂ b = node7ContextsOf R D o b := node7_contexts_det R D o o₂ b ov₂ h6
    cases hd : decodeList pk.b7 (node7ContextsOf R D o b).length with
    | none =>
      have hd2 := decodeList_cast_none pk.b7 (congrArg List.length e7) hd
      rw [stage7_of_mismatch R D o₂ ov₂ pk b hr2 hd2, stage7_of_mismatch R D o ov pk b hr hd]
      show StageOutcome.mismatch7 _ _ _ = StageOutcome.mismatch7 _ _ _
      rw [hc6, e7]
    | some b7 =>
      have hd2 := decodeList_transportBudgets e7 pk.b7 b7 hd
      rw [stage7_of_decoded R D o₂ ov₂ pk b _ hr2 hd2, stage7_of_decoded R D o ov pk b b7 hr hd]
      rw [stage7_of_decoded R D o ov pk b b7 hr hd] at hu
      exact stageW7_det R D o o₂ ov ov₂ pk b b7 e7 hprep hc6 hu

end PhaseDet

/-! ## Determinism of a stage for a fixed packet -/

section StageDet
variable (R : StoredArcState) (D : List Cell) (o o₂ : {c : Cell // ¬ R.Material c} → Rotor)
  (ov ov₂ : {u : Cell // ¬ R.erase.NDom u} → Bool) (pk : InputPacket)

/-- **Fixed-packet footprint determinism of one stage**: the same packet and a second oracle pair agreeing with the
FIRST execution's recorded questions give the same observable outcome — the same branch (completion, the same
pipeline stop, or the same packet-shape failure with the same phase, generated length and supplied length), the
same captured results, run, assembly and footprint. The second execution decodes the packet itself; nothing is
assumed about its decoded fields. -/
theorem stageRun_det (hu : ∀ q, Event.query q ∈ (stageRun R D o ov pk).footprint → q.AgreesWith R o₂ ov₂) :
    (stageRun R D o₂ ov₂ pk).forget = (stageRun R D o ov pk).forget := by
  cases hb : decodeList pk.b (siteListOf R D).length with
  | none =>
    rw [stageRun_of_mismatch R D o₂ ov₂ pk hb, stageRun_of_mismatch R D o ov pk hb]
    rfl
  | some b =>
    rw [stageRun_of_decoded R D o₂ ov₂ pk b hb, stageRun_of_decoded R D o ov pk b hb]
    rw [stageRun_of_decoded R D o ov pk b hb] at hu
    exact stage7_det R D o o₂ ov ov₂ pk b hu

/-- The observable pieces, one by one. -/
theorem stageRun_det_spec (hu : ∀ q, Event.query q ∈ (stageRun R D o ov pk).footprint → q.AgreesWith R o₂ ov₂) :
    (stageRun R D o₂ ov₂ pk).footprint = (stageRun R D o ov pk).footprint ∧
    (stageRun R D o₂ ov₂ pk).result = (stageRun R D o ov pk).result ∧
    (stageRun R D o₂ ov₂ pk).assembly = (stageRun R D o ov pk).assembly ∧
    (stageRun R D o₂ ov₂ pk).state = (stageRun R D o ov pk).state ∧
    (stageRun R D o₂ ov₂ pk).shapeFailure = (stageRun R D o ov pk).shapeFailure ∧
    (stageRun R D o₂ ov₂ pk).pipelineStop = (stageRun R D o ov pk).pipelineStop := by
  have h := stageRun_det R D o o₂ ov ov₂ pk hu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← StageOutcome.footprint_forget, h, StageOutcome.footprint_forget]
  · rw [← StageOutcome.result_forget, h, StageOutcome.result_forget]
  · rw [← StageOutcome.assembly_forget, h, StageOutcome.assembly_forget]
  · rw [← StageOutcome.state_forget, h, StageOutcome.state_forget]
  · rw [← StageOutcome.shapeFailure_forget, h, StageOutcome.shapeFailure_forget]
  · rw [← StageOutcome.pipelineStop_forget, h, StageOutcome.pipelineStop_forget]

/-- **The independently decoded fields are the reviewed transports** (the lemma that replaces `hin` for fixed
packets): when the first execution decodes `s`, the second execution — decoding the SAME packet against its own
generated sites, contexts and schedules — decodes exactly `s.transportAlong o₂ ov₂ hu`, the reviewed explicit
transport along the derived equalities. Derived from the canonical packet's invariance under transport and the
determinism above; not assumed. -/
theorem stageRun_det_inputs (s : StageInputs R D o ov) (hs : (stageRun R D o ov pk).decoded = some s)
    (hu : ∀ q, Event.query q ∈ s.chronological → q.AgreesWith R o₂ ov₂) :
    (stageRun R D o₂ ov₂ pk).decoded = some (s.transportAlong o₂ ov₂ hu) := by
  obtain ⟨hpk, _, _, _, hfp⟩ := stageRun_decoded_spec R D o ov pk s hs
  have hu' : ∀ q, Event.query q ∈ (stageRun R D o ov pk).footprint → q.AgreesWith R o₂ ov₂ := by
    rw [hfp]
    exact hu
  have hdet := stageRun_det R D o o₂ ov ov₂ pk hu'
  have h2 : stageRun R D o₂ ov₂ pk = (s.transportAlong o₂ ov₂ hu).outcome := by
    rw [hpk, ← s.toPacket_transport (s.contexts7_det o₂ ov₂ hu) (s.schedule7_det o₂ ov₂ hu) (s.sites9_det o₂ ov₂ hu)
      (s.contexts11_det o₂ ov₂ hu) (s.schedule11_det o₂ ov₂ hu)]
    exact stageRun_toPacket _
  obtain ⟨c, res, asm, h1⟩ := StageOutcome.decoded_eq_some R D _ s hs
  rw [h1, h2] at hdet
  rw [h2]
  exact (s.transportAlong o₂ ov₂ hu).outcome_decoded_of_forget c res asm hdet

end StageDet

end TurmiteLean.Parity
