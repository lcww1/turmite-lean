# The orchestrating session's reading of `SP/lrs/paper_v1.md` (246 lines, sha256 6c60e333…b2b8)

Read whole after my own note (`session_note_lrs_v1_frozen.md`, written before your text existed). Every `path:line`
below was displayed by a command of mine on 2026-12-06 between 12:56 and 12:59 UTC. "Parent" =
docs/m2_top_right_first_contact_shared_base_curve_audit.md; "note" = docs/m2_rho_ge_four_audit_corrections_note.md;
"audit" = docs/m2_rho_ge_four_reachability_anchor_audit.md.

## What agrees
Your steps 0–13 and my note's derivation agree step for step: the fixed-half-edge re-run for q★, j = r + 1,
confinement in its stated direction, the unpacking, claim A re-derived for whole-component tile agreement,
connected_iff_of_agree at T = T_u and T′ = T_r, constancy, the traversed arc, the mask, T1 at s = south, the parity.
I displayed every Lean line your text cites (Lap.lean 143, 148, 168, 176; TruchetTiles.lean 30; Propagation.lean 30;
Reflection.lean 45; TilingConnectivity.lean 18, 20; ContactPersistence.lean 47–49; Returns.lean 112; Bounds.lean 62,
69, 93–95, 143–144; Contact.lean 168; StoppedShadow.lean 97–99, 151–153; Companions.lean 30–31, 34–35, 38, 43,
93–94; Shadow.lean 51, 55, 59; FirstContact.lean 201, 204, 208, 224, 226) and found each where you put it.
I take over one citation of yours: my note rested "one entry side per arc" on the docstring of changeMask; your
arcEntry_pair (Symbols.lean:119) with arcEntry_mem (103) is the Lean statement for it.

## Findings

**F1 (step 0, your lines 79–80; A.4, your line 144) — the inherited hypotheses of P★ name the failed slide, and your
text does not.** You write that the note "retains the reachability audit's hypotheses (its line 9, citing a record
line I did not open); its steps 2–3 as written name none on ρ, and (H=) gives 4 ≤ ρ anyway". The record line is
line 16 of docs/m2_rho_ge_four_audit_corrections_instruction_verbatim.md: "Retain the audit’s hypotheses: ordered odd
returns u < v on the actual blank trajectory, BlankReturnDataEq u v, FirstSinglePass u v ρ, failure of the immediate
+2 slide, and ρ ≥ 4." The audit's (H), its line 13, likewise has "¬ BlankReturnDataEq (u + 2) (v + 2) and ρ ≥ 4".
(H=) gives 4 ≤ ρ and does NOT give the failed slide; the commission's admissible pair has none ("requires no failed
slide or support hypothesis at c★" is said of the Lean result only). So step 0 has to say, each with its line:
 (a) under which hypotheses the inherited argument is stated — including the failed slide;
 (b) what its steps name as premises: audit line 34, "its premises are u < v and the rotor conjunct of `def
     BlankReturnDataEq`"; audit line 36 (field_eq_toggle, Shadow.lean:66: odd i and j, BlankReturnDataEq i j);
     note line 26, "It uses only F-membership, the two outside neighbours and c ∈ M";
 (c) the parent's own reading: its line 15, "§4 adds FirstSinglePass u v ρ and the earlier paper results on c★;
     4 ≤ ρ and terminality are never used", and its line 9, "terminal or not";
 (d) the status that follows: P★ is a PREMISE of the corollary, cited and not re-derived; at a pair whose +2 slide
     does not fail it rests on (b) and (c) — an earlier report's reading (EP) — and not on the note's hypotheses as
     written. No sentence may say or imply that this milestone checked that the failed slide is unused.
A.4's last item ("4 ≤ ρ and ¬ BlankReturnDataEq (u + 2) (v + 2): never") is true of steps 1–13 only: say so, and
point to step 0 for P★.

**F2 (header, your lines 11–12).** "(7a95453d lacks only the parent and its record)": `git diff --name-status
7a95453d 487ffcd1` lists exactly two added paths, the parent and
docs/m2_top_right_first_contact_shared_base_curve_instruction_verbatim.md — your parenthesis is right. In the report
the tags should name the tree they are read in once: the milestone's commit, whose parent is 487ffcd1.

**F3 (R1, your lines 204–206).** A replacement passage must stand alone. R1 says "kernel-checked … for every cell y
in a row ≤ −1 and every side b with δ ⟨y, b⟩ = 1, without FirstSinglePass". Say what is separated and under what:
for odd u < v with BlankReturnDataEq u v and a top-right cell c of F, NO side s of c has ⟨c, s⟩ T_u-connected to
⟨y, b⟩; the theorem has no ρ, no FirstSinglePass and no SinglePass hypothesis. "Without FirstSinglePass" alone
understates it.

**F4 (R9, your line 232; your (iv) lines 239–241).** "(KC; on paper S5)": the rows ≤ −1 separation is S2–S3 on
paper (parent lines 41, 43); S5 (line 47) adds the mirror pair and the sentence "FirstSinglePass supplies a
first-contact cell, so every admissible pair has a separated one". Suggested: "(KC; on paper S2–S3, as S5 uses
them)". A wording point, no error.

## Not findings (so that you need not look for them)
- Step 13: `gap_six` (Bounds.lean:149: i + 6 ≤ j for odd i < j with equal data) states the same least gap that you
  derive from firstSinglePass_three_le; either citation is fine.
- B.1 (iii), "no source read decides whether y is exchanged in between": stands (parent line 61).
- Other arc phrases of the parent (its lines 25 and 33) are not commissioned for replacement; the report says only
  that no other sentence of the parent was re-audited.
